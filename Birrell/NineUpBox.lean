module

public import Birrell.NineDefs

@[expose] public section
set_option autoImplicit false
namespace Birrell.Nine.Box
open Lat Five
noncomputable section


/-- Directed integer enclosures with fifteen places after the decimal point.
A failed sign test propagates through the flag. -/
structure Band where
  lo : ℕ
  hi : ℕ
  ok : Bool

def K : ℕ := 1000000000000000
def pt (n : ℕ) : Band := ⟨n,n,true⟩
def int (n : ℕ) : Band := pt (K*n)
def add (a b : Band) : Band := ⟨a.lo+b.lo,a.hi+b.hi,a.ok && b.ok⟩
def sub (a b : Band) : Band :=
  ⟨a.lo-b.hi,a.hi-b.lo,a.ok && b.ok && decide (b.hi ≤ a.lo)⟩
def mul (a b : Band) : Band :=
  ⟨a.lo*b.lo/K,a.hi*b.hi/K+1,a.ok && b.ok⟩
def quot (a b : Band) : Band :=
  ⟨a.lo*K/b.hi,a.hi*K/b.lo+1,a.ok && b.ok && decide (0 < b.lo)⟩
def newton (n : ℕ) : ℕ → ℕ
  | 0 => 1 <<< ((n.log2 / 2) + 1)
  | k+1 =>
    let m := newton n k
    (m + n/m)/2
def root (a : Band) : Band :=
  let l := newton (a.lo*K) 8
  let r := newton (a.hi*K) 8 + 1
  ⟨l,r,a.ok && decide (l*l ≤ a.lo*K) && decide (a.hi*K ≤ r*r)⟩

def Holds (a : Band) (x : ℝ) := a.ok = true → a.lo ≤ K*x ∧ K*x ≤ a.hi

variable {a b : Band} {x y : ℝ}

theorem pos : 0 < (K:ℝ) := by norm_num [K]

theorem exactPoint (n : ℕ) {x : ℝ} (e : K*x = (n:ℝ)) : Holds (pt n) x :=
  fun _ => ⟨e.ge,e.le⟩

theorem number (n : ℕ) : Holds (int n) (n:ℝ) :=
  exactPoint (K*n) (by push_cast; rfl)

theorem plus (p : Holds a x) (q : Holds b y) : Holds (add a b) (x+y) := by
  intro h
  change (a.ok && b.ok) = true at h
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
  simp only [add,Nat.cast_add,mul_add]
  exact ⟨add_le_add (p ha).1 (q hb).1,add_le_add (p ha).2 (q hb).2⟩

theorem minus (p : Holds a x) (q : Holds b y) : Holds (sub a b) (x-y) := by
  intro h
  simp only [sub,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨ha,hb⟩,k⟩ := h
  obtain ⟨l,u⟩ := p ha
  obtain ⟨l',u'⟩ := q hb
  have f : b.lo ≤ a.hi := by exact_mod_cast l'.trans (u'.trans ((Nat.cast_le.mpr k).trans (l.trans u)))
  simp only [sub,Nat.cast_sub k,Nat.cast_sub f,mul_sub]
  exact ⟨sub_le_sub l u', sub_le_sub u l'⟩

private theorem left (n : ℕ) {m : ℕ} (_h : 0 < m) :
    ((n/m:ℕ):ℝ)*m ≤ n := by exact_mod_cast Nat.div_mul_le_self n m
private theorem right (n : ℕ) {m : ℕ} (h : 0 < m) :
    (n:ℝ) ≤ ((n/m+1:ℕ):ℝ)*m := by
  have e : n ≤ (n/m+1)*m := by simpa [Nat.add_mul] using (Nat.lt_div_mul_add (a:=n) h).le
  exact_mod_cast e

theorem times (p : Holds a x) (q : Holds b y) : Holds (mul a b) (x*y) := by
  intro h
  simp only [mul,Bool.and_eq_true] at h
  obtain ⟨l,u⟩ := p h.1
  obtain ⟨l',u'⟩ := q h.2
  have k : 0 < K := by unfold K; decide
  have e : (K:ℝ)*(x*y)*K = K*x*(K*y) := by ring
  constructor
  · apply le_of_mul_le_mul_right _ pos
    rw [e]
    refine (left _ k).trans ?_
    rw [Nat.cast_mul]
    exact mul_le_mul l l' (by positivity) ((Nat.cast_nonneg _).trans l)
  · apply le_of_mul_le_mul_right _ pos
    rw [e]
    refine le_trans ?_ (right _ k)
    rw [Nat.cast_mul]
    exact mul_le_mul u u' ((Nat.cast_nonneg _).trans l') (by positivity)


theorem div (p : Holds a x) (q : Holds b y) : Holds (quot a b) (x/y) := by
  intro h
  simp only [quot,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨ha,hb⟩,k⟩ := h
  obtain ⟨l,u⟩ := p ha
  obtain ⟨l',u'⟩ := q hb
  have posY := (Nat.cast_pos (α:=ℝ) |>.mpr k).trans_le l'
  have kh : 0 < b.hi := by exact_mod_cast posY.trans_le u'
  have e : (K:ℝ)*(x/y)*(K*y)=K*x*K := by
    have py : 0 < y := pos_of_mul_pos_right posY pos.le
    field_simp
  change ((a.lo*K/b.hi:ℕ):ℝ) ≤ _ ∧ _ ≤ ((a.hi*K/b.lo+1:ℕ):ℝ)
  constructor
  · apply le_of_mul_le_mul_right _ posY
    rw [e]
    refine (mul_le_mul_of_nonneg_left u' (Nat.cast_nonneg _)).trans ((left _ kh).trans ?_)
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right l pos.le
  · apply le_of_mul_le_mul_right _ posY
    rw [e]
    refine le_trans ?_ ((right _ k).trans (mul_le_mul_of_nonneg_left l' (Nat.cast_nonneg _)))
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right u pos.le

theorem sqr (p : Holds a x) : Holds (mul a a) (x^2) := by rw [sq]; exact times p p

theorem sqrt (p : Holds a x) : Holds (root a) (Real.sqrt x) := by
  intro h
  have ok : a.ok = true ∧ (root a).lo*(root a).lo ≤ a.lo*K ∧
      a.hi*K ≤ (root a).hi*(root a).hi := by
    simp only [root,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
    exact ⟨h.1.1,h.1.2,h.2⟩
  obtain ⟨l,u⟩ := p ok.1
  have e : (K:ℝ)*Real.sqrt x=Real.sqrt (K*x*K) := by
    rw [show (K:ℝ)*x*K=K^2*x by ring,Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq pos.le]
  rw [e]
  have xl : ((a.lo*K:ℕ):ℝ) ≤ K*x*K := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right l pos.le
  have xu : (K:ℝ)*x*K ≤ ((a.hi*K:ℕ):ℝ) := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right u pos.le
  constructor
  · apply (Real.le_sqrt (by positivity) ((Nat.cast_nonneg _).trans xl)).mpr
    refine le_trans ?_ xl
    rw [sq]; exact_mod_cast ok.2.1
  · refine Real.sqrt_le_iff.mpr ⟨by positivity,xu.trans ?_⟩
    rw [sq]; exact_mod_cast ok.2.2

theorem gt (p : Holds a x) (h : a.ok && decide (0 < a.lo)) : 0 < x := by
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  exact pos_of_mul_pos_right ((Nat.cast_pos.mpr h.2).trans_le (p h.1).1) pos.le

theorem lt (p : Holds a x) (q : Holds b y) (h : a.ok && b.ok && decide (a.hi < b.lo)) :
    x < y := by
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  apply lt_of_mul_lt_mul_left _ pos.le
  exact (p h.1.1).2.trans_lt ((Nat.cast_lt.mpr h.2).trans_le (q h.1.2).1)

end
end Birrell.Nine.Box
