module

public import Birrell.NineNumFloor
public import Birrell.NineRoot

@[expose] public section
set_option autoImplicit false
namespace Birrell.Nine
noncomputable section


variable {m θ z t l a b c f g Δ δ : ℝ} {n : ℕ}

/-- Rational tests for a positive root bracket and for three square roots. -/
def InputChecks (m θ z l a b c : ℝ) : Prop :=
  let e := m/(1-θ)
  θ < 1 ∧ 0 < e ∧ e < 3/4 ∧ 0 ≤ z ∧ z ≤ 1/3 ∧ 1 < B e z ∧
  0 < l ∧ 1 < lhs e z l ∧ lhs e z (l+step) < 1 ∧
  RootBox (A e z) a ∧ RootBox (B e z) b ∧ RootBox (C e) c ∧
  0 < a-(b+step)-(c+step)

def lowL (θ a b c : ℝ) := (1-θ)*((a-(b+step)-(c+step))^2/3)
def highL (θ a b c : ℝ) := (1-θ)*((a+step-b-c)^2/3)

theorem data_bracket (h : InputChecks m θ z l a b c) :
    ∃ t, Data m θ z t ∧
      mixP θ l < mixP θ t ∧ mixP θ t < mixP θ (l+step) ∧
      lowL θ a b c < mixL m θ z ∧ mixL m θ z < highL θ a b c := by
  obtain ⟨hθ,he,he',hz,hz',hb,hl,h₁,h₂,ra,rb,rc,hp⟩ := h
  obtain ⟨x,y⟩ := rootBox ra
  obtain ⟨u,v⟩ := rootBox rb
  obtain ⟨j,k⟩ := rootBox rc
  have mem {r s : ℝ} (p : r < s) : mixP θ r < mixP θ s := by
    unfold mixP
    exact add_lt_add_right (mul_lt_mul_of_pos_left (add_lt_add_right
      (div_lt_div_of_pos_right p (by norm_num)) _) (sub_pos.mpr hθ)) _
  obtain ⟨t,r,s,eq⟩ := bracket he he' hz hz' hb hl
    (lt_add_of_pos_right _ (by norm_num [step])) h₁ h₂
  refine ⟨t,⟨he,he',hz,hz',hb,hl.trans r,eq⟩,mem r,mem s,?_⟩
  have q := sub_lt_sub (sub_lt_sub x v) k
  have r := sub_lt_sub (sub_lt_sub y u) j
  have bnd {α β : ℝ} (p : 0 < α) (e : α < β) :
      (1-θ)*(α^2/3) < (1-θ)*(β^2/3) :=
    mul_lt_mul_of_pos_left (div_lt_div_of_pos_right
      ((sq_lt_sq₀ p.le (p.trans e).le).mpr e) (by norm_num)) (sub_pos.mpr hθ)
  exact ⟨bnd hp q,bnd (hp.trans q) r⟩

/-- A margin in the last table lies strictly inside the interval that
rounds to the displayed number, in the units of that column. -/
def Rounded (value approx : ℝ) : Prop :=
  0 < value ∧ approx-0.0005 < value ∧ value < approx+0.0005

def ScoreWindow (m θ z Δ : ℝ) : Prop :=
  ∃ t, Data m θ z t ∧ Rounded ((mixP θ t - mixL m θ z/5 - T0)*1000000) Δ

def PairWindow (m θ z Δ δ : ℝ) : Prop :=
  z = pairLatitude m θ ∧
  ∃ t, Data m θ z t ∧ Rounded ((mixP θ t - p0)*1000000) Δ ∧
    Rounded ((L0 - mixL m θ z)*1000000000) δ

theorem ScoreWindow.cert (h : ScoreWindow m θ z Δ) : ScoreCert m θ z := by
  obtain ⟨t,d,p,_⟩ := h
  exact ⟨t,d,by linarith only [p]⟩

theorem PairWindow.cert (h : PairWindow m θ z Δ δ) : PairCert m θ z := by
  obtain ⟨_,t,d,⟨p,_⟩,l,_⟩ := h
  exact ⟨t,d,by linarith only [p],by linarith only [l]⟩

theorem check_score (l a b c : ℝ)
    (h : InputChecks m θ z l a b c)
    (q : 0.0005 < Δ ∧
      Δ-0.0005 < (mixP θ l - highL θ a b c/5 - T0)*1000000 ∧
      (mixP θ (l+step) - lowL θ a b c/5 - T0)*1000000 < Δ+0.0005) :
    ScoreWindow m θ z Δ := by
  obtain ⟨t,d,i,j,k,r⟩ := data_bracket h
  exact ⟨t,d,by linarith only [q.1,q.2.1,i,r],by linarith only [q.2.1,i,r],
    by linarith only [q.2.2,j,k]⟩

theorem check_pair (l a b c f g : ℝ) (n : ℕ)
    (h : InputChecks m θ z l a b c)
    (w : FloorChecks m θ z c f g n)
    (q : 0.0005 < Δ ∧
      Δ-0.0005 < (mixP θ l - p0)*1000000 ∧
      (mixP θ (l+step) - p0)*1000000 < Δ+0.0005)
    (p : 0.0005 < δ ∧
      δ-0.0005 < (L0 - highL θ a b c)*1000000000 ∧
      (L0 - lowL θ a b c)*1000000000 < δ+0.0005) :
    PairWindow m θ z Δ δ := by
  obtain ⟨t,d,i,j,k,r⟩ := data_bracket h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,rc,_⟩ := h
  exact ⟨pair_latitude rc w,t,d,⟨by linarith only [q.1,q.2.1,i],by linarith only [q.2.1,i],
    by linarith only [q.2.2,j]⟩,by linarith only [p.1,p.2.1,r],by linarith only [p.2.1,r],
    by linarith only [p.2.2,k]⟩

end
end Birrell.Nine
