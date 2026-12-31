module

public import Birrell.NineCyclic
public import Birrell.NineRoot

@[expose] public section
set_option autoImplicit false
namespace Birrell.Nine
open Matrix Lat.Trine
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
local notation "Mat" => M 3 3
local notation "Ket" => Fin 3 → ℂ
set_option maxHeartbeats 850000


variable {e z t : ℝ}

def signed (e z : ℝ) (i : Fin 3) := (4:ℂ) • Lat.part (family e z) i

def Eigen (H : Mat) (t : ℝ) : Prop := ∃ y : Ket, y ≠ 0 ∧ H *ᵥ y = t • y

/-- The positive eigenvalue equation of Appendix E, including simplicity
of the associated eigenspace. -/
theorem eigen_iff (he : 0 < e) (he' : e < 3/4) (hz : 0 ≤ z)
    (hb : 1 < B e z) (ht : 0 < t) (i : Fin 3) :
    (Eigen (signed e z i) t ↔ eqn e z t) ∧
    ∃ x : Ket, ∀ y : Ket, signed e z i *ᵥ y = t • y → ∃ u : ℂ, y = u • x := by
  have k : 0 < 3-C e := by unfold C; linarith
  have a : 0 < A e z := by unfold A; positivity
  have b := zero_lt_one.trans hb
  have c : 0 < C e := by unfold C; positivity
  have s {x : ℝ} (p : 0 < x) : x = 3*(amp x)^2 := by
    rw [amp,div_pow,Real.sq_sqrt p.le,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    ring
  unfold signed family
  rw [signed_eq (s a) (s b) (s c),smul_smul,
    show (4:ℂ)*(1/4)=1 by norm_num,one_smul]
  exact trine_spectrum (s a) (s b) (s c) a hb c ht i

theorem unique_positive_eigen (he : 0 < e) (he' : e < 3/4) (hz : 0 ≤ z)
    (hb : 1 < B e z) (i : Fin 3) :
    ∃! t, 0 < t ∧ Eigen (signed e z i) t := by
  obtain ⟨t,⟨ht,h⟩,u⟩ := unique_root he he' hz hb
  refine ⟨t,⟨ht,(eigen_iff he he' hz hb ht i).1.mpr h⟩,?_⟩
  rintro x ⟨hx,f⟩
  exact u x ⟨hx,(eigen_iff he he' hz hb hx i).1.mp f⟩

end
end Birrell.Nine
