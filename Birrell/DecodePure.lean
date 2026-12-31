module

public import Birrell.DecodeGeometry
public import Birrell.DecodeMargin

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

variable {P : Matrix ι ι ℂ} {O : Fin 3 → Matrix ι ι ℂ}

theorem pure_margin {e : ℝ} (lo : 0 ≤ e) (hi : e ≤ 1/2)
    (hp : IsStarProjection P) (hr : P.rank ≤ 2)
    (hO : ∀ j, BinaryObservable (O j)) (u : Fin 3 → ℝ)
    {A : Matrix ι (Fin 4) ℂ} (ha : WeightedFour A) :
    0 ≤ margin e u (response (pureLetters A) O) (projectorCost P (A*Aᴴ)) ∧
    (e < 1/2 → u = (fun _ => C e) →
      margin e u (response (pureLetters A) O) (projectorCost P (A*Aᴴ)) = 0 →
      A*Aᴴ*P = (((1-e)/2:ℝ):ℂ) • P ∧ Shape e P A) := by
  obtain ⟨q,a,b,V,ho,he⟩ := gram_spectrum ha
  obtain ⟨T,ht,f,g⟩ := transport ho.nn he
  obtain ⟨hc,eq⟩ := plane_bound ho ht hp hr f
  have hx : WeightedFour (frame V (spec q a b)) := by
    rw [diag_weighted,frame_gram V ho.nn,← he]
    exact diag_weighted.mp ha
  have hh := tangent lo hi hx ho (frame_gram V ho.nn) hc u (response (pureLetters A) O)
    (fun j => by rw [← f];exact cmp_bound (hO j) ht _ j)
  refine ⟨hh.1,?_⟩
  intro lt hu hz
  obtain ⟨rfl,ct,rfl,rfl,r⟩ := hh.2 lt hz
  rw [eq lt rfl rfl ct]
  apply geometry ho lt f g ha
  intro i l il
  simpa only [overlap,frame_gram V ho.nn,he] using r hu i l il

def ray (A : Matrix ι (Fin 4) ℂ) (i : Fin 4) : Matrix ι (Fin 1) ℂ :=
  of fun a _ => A a i

omit [DecidableEq ι] [Fintype ι] in
theorem ray_outer (A : Matrix ι (Fin 4) ℂ) (i : Fin 4) :
    pureLetters A i = ray A i * (ray A i)ᴴ := by
  ext a b : 2
  simp [ray,pureLetters,Matrix.mul_apply]

omit [DecidableEq ι] in
theorem ray_pin (P : Mat) (A : Matrix ι (Fin 4) ℂ) (i : Fin 4) :
    pureLetters A i * P * pureLetters A i = (Aᴴ*P*A) i i • pureLetters A i := by
  have z : (ray A i)ᴴ*P*ray A i = (Aᴴ*P*A) i i • (1:M 1 1) := by
    ext u v : 2
    fin_cases u; fin_cases v
    simp [Matrix.mul_apply,ray]
  rw [ray_outer,Matrix.mul_assoc _ _ P,Matrix.mul_assoc,← Matrix.mul_assoc _ (ray A i),
    ← Matrix.mul_assoc,z,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]

omit [DecidableEq ι] in
theorem pinned {A B : Matrix ι (Fin 4) ℂ} {e : ℝ} (lt : e < 1/2)
    (hp : IsStarProjection P) (ha : Shape e P A) (hb : Shape e P B)
    (i : Fin 4) (h : pureLetters A i * P = pureLetters B i * P) :
    pureLetters A i = pureLetters B i := by
  have h' := congrArg Matrix.conjTranspose h
  simp only [ray_outer,conjTranspose_mul,conjTranspose_conjTranspose,
    show Pᴴ=P from hp.isSelfAdjoint] at h'
  rw [← ray_outer,← ray_outer] at h'
  have k : (Aᴴ*P*A) i i • pureLetters A i = (Bᴴ*P*B) i i • pureLetters B i := by
    rw [← ray_pin,← ray_pin,h,Matrix.mul_assoc,h',← Matrix.mul_assoc]
  rw [ha.1,hb.1] at k
  have n : ((1-e:ℝ):ℂ)/4 ≠ 0 := div_ne_zero (by exact_mod_cast (show 1-e ≠ 0 by linarith)) (by norm_num)
  exact smul_right_injective _ n k

end
end Birrell.Decode
