module

public import Birrell.LatBasis
public import Birrell.LatDispersion

@[expose] public section
set_option autoImplicit false
namespace Birrell.Lat
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ}
local notation "Mat" => M d d
variable {ρ σ : Fin 4 → M d d} {P : M d d} {t : Fin 4 → ℝ} {q : ℝ}

def az (B : M 2 2) := 2 * B 0 1
def pole (B : M 2 2) := 2 * (B 0 0).re - 1
def bloch (a : ℝ) (s : ℂ) : M 2 2 :=
  !![((1+a:ℝ):ℂ)/2,s/2;star s/2,((1-a:ℝ):ℂ)/2]

theorem bloch_of {B : M 2 2} (d : Density B) : B = bloch (pole B) (az B) := by
  have r : ((B 0 0).re : ℂ) = B 0 0 := Complex.ext rfl (Complex.nonneg_iff.mp
    (d.1.diag_nonneg (i:=0))).2
  have h := d.2
  rw [trace,Fin.sum_univ_two,diag_apply,diag_apply] at h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bloch,pole,az,r,d.1.isHermitian.apply 1 0]
  linear_combination h

theorem sphere_of {B : M 2 2} (d : Density B) (e : B*B=B) :
    pole B ^ 2 + Complex.normSq (az B) = 1 := by
  have n (z : ℝ) (s : ℂ) (a : bloch z s * bloch z s = bloch z s) :
      z^2 + Complex.normSq s = 1 := by
    have q := congrArg (fun C : M 2 2 => (C 0 0).re) a
    norm_num [bloch,Matrix.mul_apply,Fin.sum_univ_two,Complex.div_re,Complex.div_im,
      Complex.normSq_apply] at q
    rw [Complex.normSq_apply]
    linarith
  exact n _ _ (by rw [← bloch_of d,e])

private theorem axis_sq (B : Fin 4 → M 2 2) (d : ∀ i, Density (B i))
    (z : ℝ) (e : ∀ j : Fin 3, pole (B j.succ)=z) (j : Fin 3) :
    2*sqF (part B j) = key z (pole (B 0)) (az (B 0)) (fun i => az (B i.succ)) j := by
  let S := fun i : Fin 3 => az (B i.succ)
  let s := 2*S j + az (B 0) - ∑ i, S i
  let w := pole (B 0)
  have eq : walsh B j = !![((w-z:ℝ):ℂ)/2,s/2;star s/2,-((w-z:ℝ):ℂ)/2] := by
    have n (i : Fin 3) : B i.succ = bloch z (S i) := by
      rw [← e i];exact bloch_of (d _)
    have k : B 0 = bloch w (az (B 0)) := bloch_of (d _)
    have r : walsh B j = 2 • B j.succ + B 0 - ∑ i : Fin 3, B i.succ := by
      rw [two_smul]
      fin_cases j <;> simp [walsh,Fin.sum_univ_three] <;> abel
    rw [r,n j]
    conv_lhs => rw [k]; enter [2,2,i];rw [n i]
    ext i l
    fin_cases i <;> fin_cases l <;>
      simp [bloch,Fin.sum_univ_three,s,two_smul] <;> ring
  rw [part,eq]
  change 2*sqF _ = ((w-z)^2 + Complex.normSq s)/16
  rw [sqF,hs_entries]
  norm_num [Fin.sum_univ_two,Complex.normSq_apply,Complex.div_re,Complex.div_im]
  ring

theorem geometry (h : Projected ρ P σ t q) {z : ℝ} {T : M d 2} (a : Axis P σ z T) :
    let k := fun j => 2*sqF (part σ j)
    (∑ j,k j) ≤ sz (min z (1/3)) + 3/8 * var3 k ∧
    1/2 + (∑ j,Real.sqrt (k j))/6 ≤ win (min z (1/3)) := by
  let B := fun i => Tᴴ*σ i*T
  have e (j : Fin 3) : pole (B j.succ) = z := by
    unfold pole B
    rw [a.equal];ring
  have b (i) := axis_state h a i
  have s (i) : pole (B i)^2 + Complex.normSq (az (B i)) = 1 :=
    sphere_of (b i).1 (b i).2
  have r := lemma11_bound (s:= fun j => az (B j.succ)) a.lo (s 0)
    (fun j => by rw [← e j]; exact s j.succ)
  have k (j) : part B j = Tᴴ * part σ j * T := by
    fin_cases j <;> simp [part,walsh,B,Matrix.mul_add,Matrix.mul_sub,Matrix.add_mul,
      Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul]
  have c (j) : P*part σ j = part σ j ∧ part σ j*P = part σ j := by
    fin_cases j <;> simp [part,walsh,Matrix.mul_add,Matrix.mul_sub,Matrix.add_mul,
      Matrix.sub_mul,h.inside,insideR h]
  have v : (fun j => 2*sqF (part σ j)) =
      key z (pole (B 0)) (az (B 0)) (fun i => az (B i.succ)) := by
    funext j
    rw [← axis_sq B (fun i => (b i).1) z e j,k]
    rw [sqF,sqF,hs,hs,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc Tᴴ,
      Matrix.mul_assoc (Tᴴ*_) T,a.row,Matrix.mul_assoc _ P,(c j).1,
      Matrix.mul_assoc Tᴴ,trace_mul_cycle,a.row,trace_mul_comm P,Matrix.mul_assoc,(c j).2]
  rw [v];exact r

end
end Birrell.Lat
