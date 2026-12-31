module

public import Birrell.NineCycAbs
public import Birrell.NineCycState

@[expose] public section
set_option autoImplicit false
namespace Birrell.Nine
open Matrix Lat.Trine
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
local notation "Mat" => M 3 3
local notation "Ket" => Fin 3 → ℂ
set_option maxHeartbeats 850000


variable {a b c α β χ t : ℝ}

private theorem resolvent (h : 0 < α+t) (k : 0 < β-1+t) (l : 0 < χ+t)
    (a b c : ℝ) (i : Fin 3) :
    (debit α β χ+t • (1:Mat)) *ᵥ Lat.Trine.ket (a/(α+t)) (b/(β-1+t)) (c/(χ+t)) i = Lat.Trine.ket a b c i := by
  have aux (r v : ℝ) (p : 0 < r+t) (u : ℂ) :
      (r:ℂ)*(↑(v/(r+t))*u) + t • (↑(v/(r+t))*u) = ↑v*u := by
    rw [Complex.real_smul,← add_mul,← mul_assoc,← Complex.ofReal_add,← Complex.ofReal_mul,
      mul_div_cancel₀ v p.ne']
  have aux' : (α:ℂ)*↑(a/(α+t)) + t • (↑(a/(α+t)):ℂ) = ↑a := by
    simpa only [mul_one] using aux α a h 1
  rw [add_mulVec,smul_mulVec,one_mulVec]
  funext j
  simp only [debit,Pi.add_apply,Pi.smul_apply,mulVec_diagonal]
  fin_cases j
  · exact aux'
  · exact aux (β-1) b k _
  · exact aux χ c l _

private theorem pair_half (ha : α = 3*a^2) (hb : β = 3*b^2) (hc : χ = 3*c^2)
    (eq : (2:ℝ)/3*(α/(α+t) + β/(β-1+t) + χ/(χ+t)) = 1) :
    a/(α+t)*a + b/(β-1+t)*b + c/(χ+t)*c = 1/2 := by
  calc
    _ = (α/(α+t) + β/(β-1+t) + χ/(χ+t))/3 := by rw [ha,hb,hc]; ring
    _ = _ := by linarith

theorem trine_norm (ha : α = 3*a^2) (hb : β = 3*b^2) (hc : χ = 3*c^2)
    (hs : a^2+b^2+c^2 = 1) (h : 0 < α) (k : 1 < β) (l : 0 < χ) (ht : 0 < t)
    (eq : (2:ℝ)/3*(α/(α+t) + β/(β-1+t) + χ/(χ+t)) = 1) (i : Fin 3) :
    traceNorm (Lat.part (letters a b c) i) = t/2 := by
  let m := a/(α+t)
  let n := b/(β-1+t)
  let o := c/(χ+t)
  have sum : m*a+n*b+o*c = 1/2 := pair_half ha hb hc eq
  have pos : 0 < m*m+n*n+o*o := by
    have a0 : a ≠ 0 := by intro f; rw [f] at ha; linarith
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
      (mul_self_pos.mpr (div_ne_zero a0 (by positivity))) (mul_self_nonneg _)) (mul_self_nonneg _)
  rw [signed_eq ha hb hc]
  apply cyclic_norm (debit_psd h.le k.le l.le) pos ht (resolvent (α:=α) (β:=β) (χ:=χ) (t:=t)
    (by positivity) (by linarith) (by positivity) a b c i)
  · rw [pair_same,sum]; norm_num
  · rw [pair_same,mul_comm a,mul_comm b,mul_comm c,sum]; norm_num
  · exact pair_same m n o m n o i
  · change (letter a b c i + letter a b c i - debit α β χ).trace = 0
    rw [debit_eq ha hb hc]
    simp only [trace_sub,trace_add, (letter_density hs _).2,pole,
      (letter_density (a:=0) (b:=1) (c:=0) (by norm_num) 0).2]
    ring

/-- Linear algebra of the secular equation. Every eigenvector with
positive eigenvalue is a multiple of the corresponding resolvent vector. -/
private theorem secular {D : Mat} {x w : Ket} (hd : D.PosSemidef) (ht : 0 < t)
    (r : (D+t • (1:Mat)) *ᵥ x = w) :
    ((∃ y : Ket, y ≠ 0 ∧ (outer w + outer w - D) *ᵥ y = t • y) ↔
      star w ⬝ᵥ x = 1/2) ∧
    (∀ y : Ket, (outer w + outer w - D) *ᵥ y = t • y → ∃ u : ℂ, y = u • x) := by
  have hd' : (D+t • (1:Mat)).PosDef :=
    PosDef.posSemidef_add hd (PosDef.one.smul ht)
  have exp (y : Ket) :
      (outer w + outer w - D) *ᵥ y = t • y ↔ y = (2*(star w ⬝ᵥ y)) • x := by
    rw [← hd'.mulVec_injective.eq_iff (a:=y) (b:=(2*(star w ⬝ᵥ y)) • x),
      mulVec_smul,r,sub_mulVec,add_mulVec,add_mulVec,smul_mulVec,one_mulVec,
      outer,vecMulVec_mulVec]
    rw [show (MulOpposite.op (star w ⬝ᵥ y)) • w = (star w ⬝ᵥ y) • w by
      ext; simp [mul_comm]]
    rw [← add_smul,← two_mul,sub_eq_iff_eq_add',eq_comm]
  refine ⟨⟨?_,?_⟩, fun y h => ⟨_,(exp y).mp h⟩⟩
  · rintro ⟨y,hy,f⟩
    have e := (exp y).mp f
    have nz : star w ⬝ᵥ y ≠ 0 := by intro v; rw [v,mul_zero,zero_smul] at e; exact hy e
    have a := congrArg (fun b => star w ⬝ᵥ b) e
    change star w ⬝ᵥ y = star w ⬝ᵥ ((2*(star w ⬝ᵥ y)) • x) at a
    rw [dotProduct_smul,smul_eq_mul,mul_comm (2:ℂ),mul_assoc] at a
    exact (eq_div_iff (by norm_num : (2:ℂ) ≠ 0)).mpr
      (by rw [mul_comm]; exact mul_left_cancel₀ nz (by rw [← a,mul_one]))
  · intro e
    refine ⟨x,?_,(exp x).mpr ?_⟩
    · intro h
      rw [h,dotProduct_zero] at e
      norm_num at e
    · rw [e,show (2:ℂ)*(1/2)=1 by norm_num,one_smul]

theorem trine_spectrum (ha : α = 3*a^2) (hb : β = 3*b^2) (hc : χ = 3*c^2)
    (h : 0 < α) (k : 1 < β) (l : 0 < χ) (ht : 0 < t) (i : Fin 3) :
    let M := letter a b c i + letter a b c i - debit α β χ
    ((∃ y : Ket, y ≠ 0 ∧ M *ᵥ y = t • y) ↔
      (2:ℝ)/3*(α/(α+t) + β/(β-1+t) + χ/(χ+t)) = 1) ∧
    (∃ x : Ket, ∀ y : Ket, M *ᵥ y = t • y → ∃ u : ℂ, y = u • x) := by
  obtain ⟨f,g⟩ := secular (debit_psd h.le k.le l.le) ht
    (resolvent (by positivity) (by linarith) (by positivity) a b c i)
  refine ⟨f.trans ?_,⟨_,g⟩⟩
  rw [pair_same,← Complex.ofReal_one,← Complex.ofReal_ofNat,← Complex.ofReal_div,
    Complex.ofReal_inj]
  rw [mul_comm a,mul_comm b,mul_comm c]
  exact ⟨fun r => by
    rw [show α/(α+t) + β/(β-1+t) + χ/(χ+t) = 3*(a/(α+t)*a+b/(β-1+t)*b+c/(χ+t)*c)
      by rw [ha,hb,hc]; ring,r]
    norm_num,pair_half ha hb hc⟩

end
end Birrell.Nine
