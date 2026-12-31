module

public import Birrell.StatDesign
public import Birrell.StatPower

/-! The Markov column in Appendix G. These certificates use rational
enclosures, including upper bounds on each inverse square root checked
by squaring, and repeated outward rounding on a grid of step 10⁻²¹. -/
@[expose] public section
set_option autoImplicit false

namespace Birrell.Stat
open Cal Ten
noncomputable section

set_option maxHeartbeats 2400000

private theorem enclose {n : ℕ} {P : Plan n} (u : Fin (n+1) → Bool → ℝ) {b : ℝ}
    (ok : ∀ i j, 0 ≤ endpointMass P (i,j) ∧
      0 < endpointG P (i,j) ∧ 0 < u i j ∧ 1 ≤ (u i j)^2 * endpointG P (i,j))
    (estimate : (∑ i, ∑ j, endpointMass P (i,j) * u i j) ≤ b) :
    0 ≤ inverseMoment (endpointMass P) (endpointG P) ∧
    inverseMoment (endpointMass P) (endpointG P) ≤ b := by
  unfold inverseMoment
  rw [Fintype.sum_prod_type]
  refine ⟨Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (ok i j).1 (inv_nonneg.mpr (Real.sqrt_nonneg _)),?_⟩
  refine le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_) estimate
  exact mul_le_mul_of_nonneg_left (Plan.inv_upper (ok i j).2.1 (ok i j).2.2) (ok i j).1

private theorem advance {q x y : ℝ} {k : ℕ} (n : ℕ)
    (h : q^k ≤ x) (u : 0 ≤ q) (h' : x^n ≤ y) : q^(k*n) ≤ y := by
  rw [pow_mul]
  exact (pow_le_pow_left₀ (pow_nonneg u _) h n).trans h'

private theorem finish {q x b : ℝ} {j : ℕ}
    (u : 0 ≤ q) (h : q^j ≤ x) (small : 316.227766016838 * x ≤ b) :
    Real.sqrt (1/(0.00001:ℝ)) * q^j ≤ b := by
  have root : Real.sqrt (1/(0.00001:ℝ)) < 316.227766016838 := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  exact (mul_le_mul root.le h (pow_nonneg u _) (by norm_num)).trans small

theorem baseline3_moment : 0 ≤ inverseMoment (endpointMass baseline3) (endpointG baseline3) ∧
    inverseMoment (endpointMass baseline3) (endpointG baseline3) ≤ 0.999999403820661247627 := by
  have m : baseline3.margin = 9857389/10000000000 := by norm_num [Plan.margin,Fin.sum_univ_succ,baseline3,B,C,A]
  apply enclose ![fun z => if z then 1.001242085345487657619 else 0.999661000098984522466,
      fun z => if z then 1.017905593578532568732 else 0.999981363088880085468,
      fun z => if z then 1.080639329318906085248 else 0.999995225025781655488,
      fun z => if z then 1.009066560519835618057 else 0.999971899801796087229]
  · intro i j
    simp only [endpointG,Plan.G,m]
    fin_cases i <;> cases j <;> norm_num [endpointMass,baseline3,B,C]
  · norm_num [Fintype.sum_bool,Fin.sum_univ_succ,endpointMass,baseline3]

private theorem baseline3_halfMillion {q : ℝ} (nn : 0 ≤ q) (le : q ≤ 0.999999403820661247627) :
    q^500000 ≤ 0.742234715080766634755 := by
  have h0 : q^1 ≤ 0.999999403820661247627 := by simpa using le
  have h1 := advance 10 h0 nn (y:=0.999994038222606792021) (by norm_num)
  have h2 := advance 10 h1 nn (y:=0.999940383825468028569) (by norm_num)
  have h3 := advance 10 h2 nn (y:=0.999403998163229162754) (by norm_num)
  have h4 := advance 10 h3 nn (y:=0.994055941072011814376) (by norm_num)
  have h5 := advance 10 h4 nn (y:=0.942124401912642276273) (by norm_num)
  have h6 := advance 5 h5 nn (y:=0.742234715080766634755) (by norm_num)
  exact h6

theorem baseline3_markov_18000000_tight :
    Real.sqrt (1/(0.00001:ℝ)) *
      (inverseMoment (endpointMass baseline3) (endpointG baseline3))^18000000 ≤ 0.0069101180049810 := by
  obtain ⟨nn,le⟩ := baseline3_moment
  have h := advance 36 (baseline3_halfMillion nn le) nn (y:=0.000021851711796278653) (by norm_num)
  exact finish nn h (by norm_num)

theorem baseline3_markov_18000000 :
    Real.sqrt (1/(0.00001:ℝ)) *
      (inverseMoment (endpointMass baseline3) (endpointG baseline3))^18000000 ≤ 0.006911 := by
  exact baseline3_markov_18000000_tight.trans (by norm_num)

theorem baseline8_moment : 0 ≤ inverseMoment (endpointMass baseline8) (endpointG baseline8) ∧
    inverseMoment (endpointMass baseline8) (endpointG baseline8) ≤ 0.999999740030607228587 := by
  have m : baseline8.margin = 686538653/1000000000000 := by norm_num [Plan.margin,Fin.sum_univ_succ,baseline8,B,C,A]
  apply enclose ![fun z => if z then 1.000786351647856993306 else 0.999785494134904801081,
      fun z => if z then 1.013591646683659849939 else 0.999986152050330792944,
      fun z => if z then 1.046018016652613355142 else 0.999995182068329172051,
      fun z => if z then 1.013089808921347170134 else 0.999993063095848126441]
  · intro i j
    simp only [endpointG,Plan.G,m]
    fin_cases i <;> cases j <;> norm_num [endpointMass,baseline8,B,C]
  · norm_num [Fintype.sum_bool,Fin.sum_univ_succ,endpointMass,baseline8]

private theorem baseline8_halfMillion {q : ℝ} (nn : 0 ≤ q) (le : q ≤ 0.999999740030607228587) :
    q^500000 ≤ 0.878108854220626205103 := by
  have h0 : q^1 ≤ 0.999999740030607228587 := by simpa using le
  have h1 := advance 10 h0 nn (y:=0.999997400309113567595) (by norm_num)
  have h2 := advance 10 h1 nn (y:=0.999974003395261239317) (by norm_num)
  have h3 := advance 10 h2 nn (y:=0.999740064362559802696) (by norm_num)
  have h4 := advance 10 h3 nn (y:=0.997403682013104882122) (by norm_num)
  have h5 := advance 10 h4 nn (y:=0.974338068490506006051) (by norm_num)
  have h6 := advance 5 h5 nn (y:=0.878108854220626205103) (by norm_num)
  exact h6

theorem baseline8_markov_40000000_tight :
    Real.sqrt (1/(0.00001:ℝ)) *
      (inverseMoment (endpointMass baseline8) (endpointG baseline8))^40000000 ≤ 0.0096353723716424 := by
  obtain ⟨nn,le⟩ := baseline8_moment
  have h := advance 80 (baseline8_halfMillion nn le) nn (y:=0.000030469722798248194) (by norm_num)
  exact finish nn h (by norm_num)

theorem baseline8_markov_40000000 :
    Real.sqrt (1/(0.00001:ℝ)) *
      (inverseMoment (endpointMass baseline8) (endpointG baseline8))^40000000 ≤ 0.009636 := by
  exact baseline8_markov_40000000_tight.trans (by norm_num)

theorem revised_moment : 0 ≤ inverseMoment (endpointMass revised) (endpointG revised) ∧
    inverseMoment (endpointMass revised) (endpointG revised) ≤ 0.999999244144352111887 := by
  have m : revised.margin = 33225737/30000000000 := by norm_num [Plan.margin,Fin.sum_univ_succ,revised,B,C,A]
  apply enclose ![fun z => if z then 1.001344272620231879799 else 0.999632908341068106214,
      fun z => if z then 1.022301349210483031643 else 0.999976905641883700641,
      fun z => if z then 1.108374047066313989066 else 0.999993854727053462102,
      fun z => if z then 1.012479421263242466431 else 0.999961643037582720099]
  · intro i j
    simp only [endpointG,Plan.G,m]
    fin_cases i <;> cases j <;> norm_num [endpointMass,revised,B,C]
  · norm_num [Fintype.sum_bool,Fin.sum_univ_succ,endpointMass,revised]

private theorem revised_halfMillion {q : ℝ} (nn : 0 ≤ q) (le : q ≤ 0.999999244144352111887) :
    q^500000 ≤ 0.685279861807482310110 := by
  have h0 : q^1 ≤ 0.999999244144352111887 := by simpa using le
  have h1 := advance 10 h0 nn (y:=0.999992441469230366271) (by norm_num)
  have h2 := advance 10 h1 nn (y:=0.999924417263164276671) (by norm_num)
  have h3 := advance 10 h2 nn (y:=0.999244429653590226007) (by norm_num)
  have h4 := advance 10 h3 nn (y:=0.992469934737564815614) (by norm_num)
  have h5 := advance 10 h4 nn (y:=0.927200364947736248961) (by norm_num)
  have h6 := advance 5 h5 nn (y:=0.685279861807482310110) (by norm_num)
  exact h6

theorem revised_markov_13000000_tight :
    Real.sqrt (1/(0.00001:ℝ)) *
      (inverseMoment (endpointMass revised) (endpointG revised))^13000000 ≤ 0.0170831205788943 := by
  obtain ⟨nn,le⟩ := revised_moment
  have h := advance 26 (revised_halfMillion nn le) nn (y:=0.000054021570572599867) (by norm_num)
  exact finish nn h (by norm_num)

theorem revised_markov_13000000 :
    Real.sqrt (1/(0.00001:ℝ)) *
      (inverseMoment (endpointMass revised) (endpointG revised))^13000000 ≤ 0.017084 := by
  exact revised_markov_13000000_tight.trans (by norm_num)

theorem revised_markov_14500000_tight :
    Real.sqrt (1/(0.00001:ℝ)) *
      (inverseMoment (endpointMass revised) (endpointG revised))^14500000 ≤ 0.0054975743904028 := by
  obtain ⟨nn,le⟩ := revised_moment
  have h := advance 29 (revised_halfMillion nn le) nn (y:=0.000017384856679884434) (by norm_num)
  exact finish nn h (by norm_num)

theorem revised_markov_14500000 :
    Real.sqrt (1/(0.00001:ℝ)) *
      (inverseMoment (endpointMass revised) (endpointG revised))^14500000 ≤ 0.005498 := by
  exact revised_markov_14500000_tight.trans (by norm_num)

theorem revised8_moment : 0 ≤ inverseMoment (endpointMass revised8) (endpointG revised8) ∧
    inverseMoment (endpointMass revised8) (endpointG revised8) ≤ 0.999999515267336856336 := by
  have m : revised8.margin = 138235297673/154800000000000 := by norm_num [Plan.margin,Fin.sum_univ_succ,revised8,B,C,A]
  apply enclose ![fun z => if z then 1.001083986567454751500 else 0.999704152783082650092,
      fun z => if z then 1.018007492860588448247 else 0.999981489526216029970,
      fun z => if z then 1.056048642364715144635 else 0.999993872926195319630,
      fun z => if z then 1.025290929779255957116 else 0.999986852295896528955]
  · intro i j
    simp only [endpointG,Plan.G,m]
    fin_cases i <;> cases j <;> norm_num [endpointMass,revised8,B,C]
  · norm_num [Fintype.sum_bool,Fin.sum_univ_succ,endpointMass,revised8]

private theorem revised8_halfMillion {q : ℝ} (nn : 0 ≤ q) (le : q ≤ 0.999999515267336856336) :
    q^500000 ≤ 0.784768593260252800515 := by
  have h0 : q^1 ≤ 0.999999515267336856336 := by simpa using le
  have h1 := advance 10 h0 nn (y:=0.999995152683942008655) (by norm_num)
  have h2 := advance 10 h1 nn (y:=0.999951527896747702759) (by norm_num)
  have h3 := advance 10 h2 nn (y:=0.999515384683327418020) (by norm_num)
  have h4 := advance 10 h3 nn (y:=0.995164401527536547837) (by norm_num)
  have h5 := advance 10 h4 nn (y:=0.952682796495695498853) (by norm_num)
  have h6 := advance 5 h5 nn (y:=0.784768593260252800515) (by norm_num)
  exact h6

theorem revised8_markov_20000000_tight :
    Real.sqrt (1/(0.00001:ℝ)) *
      (inverseMoment (endpointMass revised8) (endpointG revised8))^20000000 ≤ 0.0194833917772974 := by
  obtain ⟨nn,le⟩ := revised8_moment
  have h := advance 40 (revised8_halfMillion nn le) nn (y:=0.000061611894561655631) (by norm_num)
  exact finish nn h (by norm_num)

theorem revised8_markov_20000000 :
    Real.sqrt (1/(0.00001:ℝ)) *
      (inverseMoment (endpointMass revised8) (endpointG revised8))^20000000 ≤ 0.019484 := by
  exact revised8_markov_20000000_tight.trans (by norm_num)

theorem revised8_markov_21500000_tight :
    Real.sqrt (1/(0.00001:ℝ)) *
      (inverseMoment (endpointMass revised8) (endpointG revised8))^21500000 ≤ 0.0094164977244384 := by
  obtain ⟨nn,le⟩ := revised8_moment
  have h := advance 43 (revised8_halfMillion nn le) nn (y:=0.000029777580391017839) (by norm_num)
  exact finish nn h (by norm_num)

theorem revised8_markov_21500000 :
    Real.sqrt (1/(0.00001:ℝ)) *
      (inverseMoment (endpointMass revised8) (endpointG revised8))^21500000 ≤ 0.009417 := by
  exact revised8_markov_21500000_tight.trans (by norm_num)

theorem audited_moment : 0 ≤ inverseMoment (endpointMass audited) (endpointG audited) ∧
    inverseMoment (endpointMass audited) (endpointG audited) ≤ 0.999999520175580768097 := by
  have m : audited.margin = 25892599/24000000000 := by norm_num [Plan.margin,Fin.sum_univ_succ,audited,B,C]
  apply enclose ![fun z => if z then 1.000983063579522649622 else 0.999731723853047530156,
      fun z => if z then 1.017577742168775337943 else 0.999982048482535432042,
      fun z => if z then 1.072094440485553586638 else 0.999995941412239585622,
      fun z => if z then 1.006993422531489133951 else 0.999978364433448115699,
      fun z => if z then 1.342612038054138499793 else 0.999998968232878067288,
      fun z => if z then 1.035553497130934365402 else 0.999995816116913712998]
  · intro i j
    simp only [endpointG,Plan.G,m]
    fin_cases i <;> cases j <;> norm_num [endpointMass,audited,B,C]
  · norm_num [Fintype.sum_bool,Fin.sum_univ_succ,endpointMass,audited]

private theorem audited_halfMillion {q : ℝ} (nn : 0 ≤ q) (le : q ≤ 0.999999520175580768097) :
    q^500000 ≤ 0.786696877179387424851 := by
  have h0 : q^1 ≤ 0.999999520175580768097 := by simpa using le
  have h1 := advance 10 h0 nn (y:=0.999995201766168084012) (by norm_num)
  have h2 := advance 10 h1 nn (y:=0.999952018697704739594) (by norm_num)
  have h3 := advance 10 h2 nn (y:=0.999520290563034619204) (by norm_num)
  have h4 := advance 10 h3 nn (y:=0.995213247845982486776) (by norm_num)
  have h5 := advance 10 h4 nn (y:=0.953150511448402066956) (by norm_num)
  have h6 := advance 5 h5 nn (y:=0.786696877179387424851) (by norm_num)
  exact h6

theorem audited_markov_23000000_tight :
    Real.sqrt (1/(0.00001:ℝ)) *
      (inverseMoment (endpointMass audited) (endpointG audited))^23000000 ≤ 0.0050949697092757 := by
  obtain ⟨nn,le⟩ := audited_moment
  have h := advance 46 (audited_halfMillion nn le) nn (y:=0.000016111708890877095) (by norm_num)
  exact finish nn h (by norm_num)

theorem audited_markov_23000000 :
    Real.sqrt (1/(0.00001:ℝ)) *
      (inverseMoment (endpointMass audited) (endpointG audited))^23000000 ≤ 0.005095 := by
  exact audited_markov_23000000_tight.trans (by norm_num)

end
end Birrell.Stat
