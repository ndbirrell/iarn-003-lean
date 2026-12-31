module

public import Birrell.TenResults

@[expose] public section
set_option autoImplicit false
namespace Birrell.Cal
open Filter Topology
open Matrix Monitor Five
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {n d D : ℕ} {γ a b c ηg ηp κ : ℝ}


private theorem up10 {q x y : ℝ} {k : ℕ} (h : q^k ≤ x) (u : 0 ≤ q) (h' : x^10 ≤ y) :
    q^(k*10) ≤ y := by
  rw [pow_mul]
  exact (pow_le_pow_left₀ (pow_nonneg u _) h 10).trans h'

private theorem root_bound : Real.sqrt 100000 < 316.23 := by
  rw [Real.sqrt_lt (by norm_num) (by norm_num)]
  norm_num

/-- Six outward-rounded rational comparisons suffice for the millionth power. -/
theorem high_power {q : ℝ} (h : 0 ≤ q) (u : q ≤ 0.999978914) :
    Real.sqrt 100000 * q^1000000 < 0.00000022 := by
  have h0 : q^1 ≤ 0.999978914 := by simpa using u
  have h1 := up10 h0 h (y:=0.9997891600067478321630083906055358280439) (by norm_num)
  have h2 := up10 h1 h (y:=0.9978935993508080099156817729607179580148) (by norm_num)
  have h3 := up10 h2 h (y:=0.9791345376853670477923769011661013125207) (by norm_num)
  have h4 := up10 h3 h (y:=0.8098856427051580947282137376345520195369) (by norm_num)
  have h5 := up10 h4 h (y:=0.1214051194335754539357940953167169883054) (by norm_num)
  have h6 := up10 h5 h (y:=0.0000000006956167089476301129376902042616) (by norm_num)
  apply lt_of_le_of_lt (mul_le_mul root_bound.le h6 (by positivity) (by norm_num))
  norm_num

/-- Six outward-rounded rational comparisons suffice for the millionth power. -/
theorem blind_power {q : ℝ} (h : 0 ≤ q) (u : q ≤ 0.999930742) :
    Real.sqrt 100000 * q^1000000 < 0.0000000000000000000000000003 := by
  have h0 : q^1 ≤ 0.999930742 := by simpa using u
  have h1 := up10 h0 h (y:=0.9993076358103152740980668007739750832336) (by norm_num)
  have h2 := up10 h1 h (y:=0.9930978898913888320868236858249978698022) (by norm_num)
  have h3 := up10 h2 h (y:=0.9330836749015354629966888558797886221040) (by norm_num)
  have h4 := up10 h3 h (y:=0.5002716718287130858634842268182401194454) (by norm_num)
  have h5 := up10 h4 h (y:=0.0009818815828577061212874455521621060140) (by norm_num)
  have h6 := up10 h5 h (y:=0.0000000000000000000000000000008328966983) (by norm_num)
  apply lt_of_le_of_lt (mul_le_mul root_bound.le h6 (by positivity) (by norm_num))
  norm_num

end
end Birrell.Cal
