module

public import Birrell.StatResults

/-! Numerical certificates for the first-crossing correction in Appendix G.
The exponential is bounded using 1-x ≤ exp(-x) at scale 10⁻¹², followed
by twelve outward-rounded tenth powers. All checks use rational arithmetic. -/
@[expose] public section
set_option autoImplicit false

namespace Birrell.Stat
open Cal Ten
noncomputable section

set_option maxHeartbeats 2400000

private theorem small_exp (x q : ℝ) (hx : x < 1) (hu : 1/(1-x) ≤ q) :
    Real.exp x ≤ q := by
  refine le_trans ((le_div_iff₀ (sub_pos.mpr hx)).mpr ?_) hu
  have t := mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg x) (Real.exp_pos x).le
  rwa [Real.exp_neg,mul_inv_cancel₀ (Real.exp_pos x).ne'] at t

private theorem grow {x q : ℝ} (y u : ℝ) (h : Real.exp x ≤ q)
    (e : y = (10 : ℕ)*x) (p : q^10 ≤ u) : Real.exp y ≤ u := by
  rw [e,Real.exp_natCast_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos x).le h 10).trans p

private theorem power {q x y : ℝ} {k : ℕ} (n : ℕ)
    (h : q^k ≤ x) (u : 0 ≤ q) (h' : x^n ≤ y) : q^(k*n) ≤ y := by
  rw [pow_mul]
  exact (pow_le_pow_left₀ (pow_nonneg u _) h n).trans h'

theorem ell_lower : (11.51292546:ℝ) ≤ Real.log (1/0.00001) := by
  apply (Real.le_log_iff_exp_le (by norm_num)).mpr
  have h0 := small_exp 0.00000000001151292546 1.000000000011512925460132548 (by norm_num) (by norm_num)
  have h1 := grow 0.0000000001151292546 1.000000000115129254607290116 h0 (by norm_num) (by norm_num)
  have h2 := grow 0.000000001151292546 1.000000001151292546669364698 h1 (by norm_num) (by norm_num)
  have h3 := grow 0.00000001151292546 1.000000011512925526340000924 h2 (by norm_num) (by norm_num)
  have h4 := grow 0.0000001151292546 1.000000115129261228035630239 h3 (by norm_num) (by norm_num)
  have h5 := grow 0.000001151292546 1.000001151293208744145014629 h4 (by norm_num) (by norm_num)
  have h6 := grow 0.00001151292546 1.000011512991734046934422075 h5 (by norm_num) (by norm_num)
  have h7 := grow 0.0001151292546 1.000115135882227637339788748 h6 (by norm_num) (by norm_num)
  have h8 := grow 0.001151292546 1.001151955537677916663009799 h7 (by norm_num) (by norm_num)
  have h9 := grow 0.01151292546 1.011579454254937785254161664 h8 (by norm_num) (by norm_num)
  have h10 := grow 0.1151292546 1.122018454246940165881740290 h9 (by norm_num) (by norm_num)
  have h11 := grow 1.151292546 3.162277658617612890630635686 h10 (by norm_num) (by norm_num)
  have h12 := grow 11.51292546 99999.999509604593714428581005567 h11 (by norm_num) (by norm_num)
  exact h12.trans (by norm_num)

private theorem overshoot : Real.exp (-2*2.6) ≤ 0.005516564420836 := by
  rw [show (-2*2.6 : ℝ) = -5.2 by norm_num]
  have h0 := small_exp (-0.0000000000052) 0.999999999994800000000027040 (by norm_num) (by norm_num)
  have h1 := grow (-0.000000000052) 0.999999999948000000001487200 h0 (by norm_num) (by norm_num)
  have h2 := grow (-0.00000000052) 0.999999999480000000136552000 h1 (by norm_num) (by norm_num)
  have h3 := grow (-0.0000000052) 0.999999994800000013533519977 h2 (by norm_num) (by norm_num)
  have h4 := grow (-0.000000052) 0.999999948000001352135176564 h3 (by norm_num) (by norm_num)
  have h5 := grow (-0.00000052) 0.999999480000135201328564691 h4 (by norm_num) (by norm_num)
  have h6 := grow (-0.0000052) 0.999994800013519990085294072 h5 (by norm_num) (by norm_num)
  have h7 := grow (-0.000052) 0.999948001351976700830956389 h6 (by norm_num) (by norm_num)
  have h8 := grow (-0.00052) 0.999480135176569730820391242 h7 (by norm_num) (by norm_num)
  have h9 := grow (-0.0052) 0.994813496595780193648510234 h8 (by norm_num) (by norm_num)
  have h10 := grow (-0.052) 0.949328866843017931808271657 h9 (by norm_num) (by norm_num)
  have h11 := grow (-0.52) 0.594520547970998130793419355 h10 (by norm_num) (by norm_num)
  have h12 := grow (-5.2) 0.005516564420835356372148737 h11 (by norm_num) (by norm_num)
  exact h12.trans (by norm_num)

theorem baseline3_correction :
    correction (endpointMass baseline3) (endpointG baseline3) 2.6 10800000 < 0.00599215 := by
  have m : baseline3.margin = 9857389/10000000000 := by
    norm_num [Plan.margin,Fin.sum_univ_succ,baseline3,B,C,A]
  let q := max 1 (∑ j, endpointMass baseline3 j * (endpointG baseline3 j)⁻¹ ^ 2)
  have nn : 0 ≤ q := le_trans zero_le_one (le_max_left _ _)
  have h0 : q^1 ≤ 1.000000007656825566608258787 := by
    rw [pow_one]
    unfold q
    refine max_le (by norm_num) ?_
    simp only [endpointG,Plan.G,m]
    norm_num [Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_succ,endpointMass,baseline3,B,C]
  have h1 := power 10 h0 nn (y:=1.000000076568258304296640824) (by norm_num)
  have h2 := power 10 h1 nn (y:=1.000000765682846864438364745) (by norm_num)
  have h3 := power 10 h2 nn (y:=1.000007656854850858240575336) (by norm_num)
  have h4 := power 10 h3 nn (y:=1.000076571186796630650708064) (by norm_num)
  have h5 := power 10 h4 nn (y:=1.000765975763446432894643144) (by norm_num)
  have h6 := power 6 h5 nn (y:=1.004604664357145265721339118) (by norm_num)
  have h7 := power 18 h6 nn (y:=1.086209068921710606315716657) (by norm_num)
  have t : q^10800000 ≤ 1.086209068921710606315716657 := h7
  exact lt_of_le_of_lt (mul_le_mul overshoot t (pow_nonneg nn _) (by norm_num)) (by norm_num)

theorem baseline8_correction :
    correction (endpointMass baseline8) (endpointG baseline8) 2.6 24000000 < 0.00551657 := by
  have m : baseline8.margin = 686538653/1000000000000 := by
    norm_num [Plan.margin,Fin.sum_univ_succ,baseline8,B,C,A]
  let q := max 1 (∑ j, endpointMass baseline8 j * (endpointG baseline8 j)⁻¹ ^ 2)
  have nn : 0 ≤ q := le_trans zero_le_one (le_max_left _ _)
  have h0 : q^1 ≤ 1.000000000000000000000000000 := by
    rw [pow_one]
    unfold q
    refine max_le (by norm_num) ?_
    simp only [endpointG,Plan.G,m]
    norm_num [Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_succ,endpointMass,baseline8,B,C]
  have h1 := power 10 h0 nn (y:=1.000000000000000000000000000) (by norm_num)
  have h2 := power 10 h1 nn (y:=1.000000000000000000000000000) (by norm_num)
  have h3 := power 10 h2 nn (y:=1.000000000000000000000000000) (by norm_num)
  have h4 := power 10 h3 nn (y:=1.000000000000000000000000000) (by norm_num)
  have h5 := power 10 h4 nn (y:=1.000000000000000000000000000) (by norm_num)
  have h6 := power 6 h5 nn (y:=1.000000000000000000000000000) (by norm_num)
  have h7 := power 40 h6 nn (y:=1.000000000000000000000000000) (by norm_num)
  have t : q^24000000 ≤ 1.000000000000000000000000000 := h7
  exact lt_of_le_of_lt (mul_le_mul overshoot t (pow_nonneg nn _) (by norm_num)) (by norm_num)

end
end Birrell.Stat
