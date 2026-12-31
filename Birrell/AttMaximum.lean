module

public import Birrell.AttReduction
public import Birrell.ExGap

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Att
open Matrix MeasureTheory Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {ν : Budget} {k : Count} {e γ : ℝ}

open Tilt in
theorem zero_trial (ν : Budget) (k : Count) (lo : 0 ≤ e) :
    ∃ p l, PureTrial 4 ν k e 0 p l := by
  have h := params (e:=0) (t:=0) le_rfl (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨D,hD,_⟩ := exclusion (e:=0) (t:=0) le_rfl (by norm_num) (by norm_num) (by norm_num)
  have u (i) : (P*letters (family 0 0) i).trace.re = 1-0 := h.cost i
  refine ⟨_,_,family 0 0,P,fun _ => 0,D,diag_weighted.mpr h.gram,plane.1,plane.2,
    fun j => ⟨isHermitian_zero,by simp⟩,⟨hD.1,hD.2.1,fun _ => hD.2.2⟩,
    fun _ i => ?_,(full_cost u).symm,rfl,rfl⟩
  rw [u]
  linarith

/-- Optimise over a compact slice of the hull in dimension four. -/
theorem mean_maximum (k : Count) (lo : 0 ≤ e) (γ : ℝ) :
    ∃ c p l, (c,p,l) ∈ hull 4 .mean k e ∧ c ≤ e ∧
      IsGreatest (attainable .mean k e γ) (p-γ*l) := by
  let s := hull 4 .mean k e ∩ {x : ℝ × ℝ × ℝ | x.1 ≤ e}
  have h : IsCompact s := compact_hull.inter_right (isClosed_le continuous_fst continuous_const)
  have n : s.Nonempty := by
    obtain ⟨p,l,hp⟩ := zero_trial .mean k lo
    exact ⟨(0,p,l),subset_convexHull ℝ (records _ _ _ _) hp,lo⟩
  obtain ⟨⟨c,p,l⟩,⟨hs,hc⟩,maxi⟩ := h.exists_isMaxOn n
    (f := fun z => z.2.1-γ*z.2.2) (by fun_prop)
  refine ⟨c,p,l,hs,hc,⟨p,l,realise hs (fun _ => hc),rfl⟩,?_⟩
  rintro _ ⟨u,v,ht,rfl⟩
  obtain ⟨q,hq,hz⟩ := mean_iff.mp ht
  exact maxi (a := (q,u,v)) ⟨hz,hq⟩

/-- For separate caps a single pure record is optimal, even among arbitrary
shared-seed strategies with mixed inputs and varying finite dimension. -/
theorem cap_maximum (k : Count) (lo : 0 ≤ e) (γ : ℝ) :
    ∃ c p l, PureTrial 6 .cap k e c p l ∧
      IsGreatest (attainable .cap k e γ) (p-γ*l) := by
  let s := records 6 .cap k e
  have n : s.Nonempty := by
    obtain ⟨p,l,hp⟩ := zero_trial .cap k lo
    have u := cap_trial (physical hp)
    by_contra hn
    rw [hull,show records 6 .cap k e = ∅ from Set.not_nonempty_iff_eq_empty.mp hn,
      convexHull_empty] at u
    exact u
  obtain ⟨⟨c,p,l⟩,hs,maxi⟩ := (compact_records 6 .cap k e).exists_isMaxOn n
    (f := fun z => z.2.1-γ*z.2.2) (by fun_prop)
  have t : trial .cap k e c p l := physical hs
  refine ⟨c,p,l,hs,⟨p,l,t.single t.cap,rfl⟩,?_⟩
  have sub : hull 6 .cap k e ⊆ {z : ℝ × ℝ × ℝ | z.2.1-γ*z.2.2 ≤ p-γ*l} := by
    apply convexHull_min (fun _ h => maxi h)
    rintro ⟨_,u,v⟩ hu ⟨_,w,y⟩ hw a b ha hb hab
    change u-γ*v ≤ p-γ*l at hu
    change w-γ*y ≤ p-γ*l at hw
    change a*u+b*w-γ*(a*v+b*y) ≤ p-γ*l
    linarith [mul_le_mul_of_nonneg_left hu ha,mul_le_mul_of_nonneg_left hw hb,
      congrArg (fun r => r*(p-γ*l)) hab]
  rintro _ ⟨u,v,ht,rfl⟩
  obtain ⟨q,hq⟩ := cap_iff.mp ht
  exact sub hq

/-- General attainment, with either decoder restriction and any real penalty. -/
theorem attainment (ν : Budget) (k : Count) (lo : 0 ≤ e) (γ : ℝ) :
    IsGreatest (attainable ν k e γ) (optimum ν k e γ) := by
  cases ν with
  | mean =>
    obtain ⟨_,_,_,_,_,h⟩ := mean_maximum k lo γ
    rwa [optimum,h.csSup_eq]
  | cap =>
    obtain ⟨_,_,_,_,h⟩ := cap_maximum k lo γ
    rwa [optimum,h.csSup_eq]

end
end Birrell.Decode.Att
