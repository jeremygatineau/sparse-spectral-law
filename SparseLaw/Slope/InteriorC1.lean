module

public import SparseLaw.Slope.PayContinuity

@[expose] public section


/-! # Continuous differentiability of the stationary radial observable -/
open MeasureTheory Filter Topology Set Real
open scoped NNReal ENNReal BoundedContinuousFunction ContDiff
noncomputable section
namespace SparseLaw.Slope
open PoissonLaw Stationary LogInsert LogInsert.Segment

lemma LogInsert.Base.unique_response (b : Base) {k f : C1}
    (e : b.probe.system 1 k = b.probe.system 1 f) : k = f := by
  obtain ⟨δ,h,M,_,T⟩ := b.nearby_lower
  have l := T b.probe (b.at_base _ h.le) 1 ⟨zero_le_one,le_rfl⟩ (k-f)
  have sub {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (T : X →L[ℝ] X) (x y : X) :
      T (x-y) = T x-T y := map_sub _ _ _
  have j : b.probe.system 1 (k-f) = b.probe.system 1 k - b.probe.system 1 f := sub (X := C1) _ _ _
  have w {X : Type} [NormedAddCommGroup X] (x y z : X) (e : ‖x-y‖ ≤ M * ‖z-z‖) : x = y := by
    rw [sub_self,norm_zero,mul_zero] at e
    exact sub_eq_zero.mp (norm_le_zero_iff.mp e)
  rw [j,e] at l
  exact w (X := C1) k f _ l

namespace Survival
variable {d : ℝ≥0} (hd : 1 < (d:ℝ)) {F : ℝ → ℝ}

def moving (x y : Price) : Probe (base hd x) :=
  (base hd x).insertLaw (law hd y) (spec hd y).1.1.nonneg y y.2.1

lemma move_tracks (x : Price) {δ : ℝ} (l : 0 < δ) :
    ∀ᶠ y in 𝓝 x, (base hd x).Tracks (moving hd x y) δ := by
  let b := base hd x
  have k : 0 < b.cost := by unfold Base.cost; have := b.dp; positivity
  have h := div_pos l k
  filter_upwards [nearby_marks hd x h,(continuous_subtype_val.tendsto x).eventually
    (b.price_near h)] with y A H
  have V := b.tracks_insert (spec hd y).1.1.nonneg y.2.1 A h.le H.2
  rwa [mul_div_cancel₀ _ k.ne'] at V

lemma formula (H : Matches hd F) (x : Price) {k : C1}
    (K : (base hd x).probe.system 1 k = (base hd x).probe.forcing) :
    deriv F x = eval hd k.val x := by
  obtain ⟨g,G,L⟩ := derivative hd x H
  rw [(base hd x).unique_response (K.trans G.symm)]
  exact L.deriv

theorem derivative_cont (H : Matches hd F) : ContinuousOn (deriv F) (Ioo (0:ℝ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨k,K,g,G,V⟩ := (base hd x).response_limit (moving hd x)
    (fun _ h => move_tracks hd x h)
  change Tendsto (fun y : Price => deriv F y) (𝓝 x) (𝓝 (deriv F x))
  rw [formula hd H x K]
  exact (eval_limit hd (g := fun y => (g y).val) V).congr'
    (G.mono fun y hy => (formula hd H y (k := g y) hy).symm)

theorem radial_c1 (H : Matches hd F) : ContDiffOn ℝ 1 F (Ioo (0:ℝ) 1) := by
  rw [show (1 : ℕ∞ω) = 0+1 from rfl,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo,contDiffOn_zero]
  refine ⟨fun x hx => ?_,by simp,derivative_cont hd H⟩
  obtain ⟨k,_,L⟩ := derivative hd ⟨x,hx⟩ H
  exact L.differentiableAt.differentiableWithinAt

end Survival
end SparseLaw.Slope
