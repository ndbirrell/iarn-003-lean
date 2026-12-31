module

public import Birrell.AttMean
public import Birrell.AttHull
public import Birrell.AttFixed
public import Birrell.AttSix
public import Birrell.AttLaw

@[expose] public section
set_option autoImplicit false
namespace Birrell.Decode.Att
open Matrix MeasureTheory Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {ν : Budget} {k : Count} {d : ℕ} {e c p l : ℝ}

theorem mean_trial (t : trial .mean k e c p l) :
    (c,p,l) ∈ above (hull 4 .mean k e) := by
  obtain ⟨d,ρ,P,O,D,hρ,hp,hr,ho,hd,_,rfl,rfl,rfl⟩ := t
  obtain ⟨w,A,hw,hs,ha,mix⟩ := simultaneous_refinement hρ
  apply average hw hs mix (convex_above convex_hull) P O D
  intro i
  obtain ⟨q,hq,h⟩ := four (ha i) hp hr ho hd e
  exact ⟨q,hq,subset_convexHull ℝ (records 4 .mean k e) h⟩

theorem cap_trial (t : trial .cap k e c p l) :
    (c,p,l) ∈ hull 6 .cap k e := by
  obtain ⟨d,ρ,P,O,D,hρ,hp,hr,ho,hd,hc,rfl,rfl,rfl⟩ := t
  obtain ⟨α,f,w,A,hw,hs,ha,mix,fix⟩ := fixed_refinement hρ hp
  apply average hw hs mix convex_hull P O D
  intro x
  apply subset_convexHull
  apply six (ha x) hp hr ho hd
  intro i
  rw [letters,fix]
  exact hc rfl i

/-- A finite convex decomposition supplies the physical strategy directly. -/
theorem realise (h : (c,p,l) ∈ hull d ν k e) (hc : ν = .mean → c ≤ e) :
    strategy ν k e p l := by
  obtain ⟨μ,hμ,hi,hs,he⟩ := hull_law h
  have z : (c,p,l) = (∫ x,x.1 ∂μ, ∫ x,x.2.1 ∂μ, ∫ x,x.2.2 ∂μ) := by
    rw [he,← integral_pair hi.snd.fst hi.snd.snd,← integral_pair hi.fst hi.snd]
  simp only [Prod.mk.injEq] at z
  exact ⟨_,_,μ,hμ,Prod.fst,fun x => x.2.1,fun x => x.2.2,hi.fst,hi.snd.fst,hi.snd.snd,
    hs.mono fun _ hx => physical hx, fun h => z.1 ▸ hc h,z.2.1,z.2.2⟩

/-- Exact equality of the success/loss regions. A cheaper compressed plane
is allowed in the mean model. The original seed space can be arbitrary. -/
theorem mean_iff : strategy .mean k e p l ↔ ∃ c ≤ e, (c,p,l) ∈ hull 4 .mean k e := by
  constructor
  · rintro ⟨Ω,m,μ,hμ,c,u,v,ic,iu,iv,ht,hc,rfl,rfl⟩
    have h := (convex_above (convex_hull (d:=4) (ν:=.mean) (k:=k) (e:=e))).integral_mem
      (closed_above compact_hull) (ht.mono fun _ hx => mean_trial hx) (ic.prodMk (iu.prodMk iv))
    rw [integral_pair ic (iu.prodMk iv),integral_pair iu iv] at h
    obtain ⟨q,hq,hs⟩ := h
    exact ⟨q,hq.trans (hc rfl),hs⟩
  · rintro ⟨q,hq,hs⟩
    exact realise hs fun _ => hq

theorem cap_iff : strategy .cap k e p l ↔ ∃ c, (c,p,l) ∈ hull 6 .cap k e := by
  constructor
  · rintro ⟨Ω,m,μ,hμ,c,u,v,ic,iu,iv,ht,_,rfl,rfl⟩
    have h := (convex_hull (d:=6) (ν:=.cap) (k:=k) (e:=e)).integral_mem
      compact_hull.isClosed (ht.mono fun _ hx => cap_trial hx) (ic.prodMk (iu.prodMk iv))
    rw [integral_pair ic (iu.prodMk iv),integral_pair iu iv] at h
    exact ⟨_,h⟩
  · rintro ⟨q,hs⟩
    exact realise hs (by simp)

end
end Birrell.Decode.Att
