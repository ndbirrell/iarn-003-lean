module

public import Birrell.ExBase
public import Birrell.ExLowerNorm
public import Birrell.ExLowerSplit
public import Birrell.ExLowerGram

/-! Exclusion lower bound for a triple of a binary-optimal alphabet.

The reflection obtained from the Gram matrix gives the three cyclic modes
without choosing phases for the selected states. Each has uniform diagonal
on those states. The Frobenius norm of the matrix of conditional error
vectors then satisfies the reverse triangle inequality. -/
@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode
open Matrix Triple
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius
noncomputable section

theorem Triple.scalar {e u q v y : ℝ} (hu : 0 ≤ u) (hq : 0 ≤ q) (hv : 0 ≤ v)
    (hy : 0 ≤ y) (us : u^2=2*(1-e)/3) (qs : q^2=1/3) (vs : v^2=2*e/3)
    (h : u ≤ y+q+v) : L3 e ≤ y^2 := by
  have r : Real.sqrt 3 * u = Real.sqrt (2*(1-e)) := by
    rw [← Real.sqrt_sq hu, ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3),us]
    congr 1; ring
  have t : Real.sqrt 3 * v = Real.sqrt (2*e) := by
    rw [← Real.sqrt_sq hv, ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3),vs]
    congr 1; ring
  have g : Real.sqrt 3 * q = 1 := by
    rw [← Real.sqrt_sq hq, ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3),qs]
    norm_num
  have s : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have b : max (Real.sqrt (2*(1-e)) - 1 - Real.sqrt (2*e)) 0 ≤ Real.sqrt 3*y := by
    exact max_le (by linarith [mul_le_mul_of_nonneg_left h s]) (mul_nonneg s hy)
  unfold L3
  have w := pow_le_pow_left₀ (le_max_right _ _) b 2
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at w
  linarith

theorem lower_three {e : ℝ} {A : M 4 4} {V : unitary (M 4 4)} {D : Fin 4 → M 4 4}
    (_lo : 0 ≤ e) (hi : e < 1/2) (he : Aᴴ*A = spectralMat V (spec e 0 0))
    (hn : ∀ i,(Aᴴ*A) i i=1/4) (pairs : ∀ i l, i ≠ l → overlap A i l = (1-2*e)^2/3)
    (hd : NullExclusion D) : L3 e ≤ matchLoss (letters4 A) D := by
  obtain ⟨m,hm⟩ := hd.2.2
  obtain ⟨K,kh,ks,kd,km,hx⟩ := reflection hi he hn pairs
  obtain ⟨U,Q,Z,hu,hq,hz,sum,eu,eq,ez⟩ := split_modes K kh ks kd km m
  let X := (2:ℂ) • A
  have us : ‖flashes D (X*U)‖ ^2 = 2*(1-e)/3 := by
    rw [hu.len hd hm X (hu.energy hx (t:=1) (by rw [eu,Complex.ofReal_one,one_smul]))]
    ring
  have qs : ‖flashes D (X*Q)‖ ^2 = 1/3 := by
    rw [hq.len hd hm X (hq.energy hx (t:=0) (by rw [eq,Complex.ofReal_zero,zero_smul]))]
    ring
  have zs : ‖flashes D (X*Z)‖ ^2 = 2*e/3 := by
    rw [hz.len hd hm X (hz.energy hx (t:= -1) (by simp [ez]))]
    ring
  rw [← flashes_loss hd]
  refine Triple.scalar (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    us qs zs ?_
  have z : flashes D (X*U) + flashes D (X*Q) + flashes D (X*Z) = flashes D X := by
    rw [← flashes_add,← flashes_add,← Matrix.mul_add,← Matrix.mul_add,sum,flashes_skip _ _ hm]
  have h := norm_sub_le (flashes D X) (flashes D (X*Z))
  rw [← z,add_sub_cancel_right] at h
  rw [z] at h
  have v := norm_sub_le (flashes D (X*U)+flashes D (X*Q)) (flashes D (X*Q))
  rw [add_sub_cancel_right] at v
  change ‖flashes D (X*U)‖ ≤ ‖flashes D X‖ + ‖flashes D (X*Q)‖ + ‖flashes D (X*Z)‖
  linarith

end
end Birrell.Decode
