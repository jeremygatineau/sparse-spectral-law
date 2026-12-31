module

public import SparseLaw.Slope.AbsorbRate

@[expose] public section


/-! # Joint stability of the insertion response above degree one

Work at one reference degree. The adjusted probability remains below
one locally because extinction has strictly positive probability.
Only the values of the solutions need converge in the uniform norm.
-/
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert.Base
open PoissonLaw Survival
variable (b : Base) {ι : Type} {l : Filter ι} (c : ι → Base)
    (D : Tendsto (fun i => ((c i).d:ℝ)) l (𝓝 (b.d:ℝ)))
include D

lemma rate_limit : Tendsto (fun i => b.rate (c i)) l (𝓝 1) := by
  simpa only [div_self b.dp.ne'] using! D.div_const (b.d:ℝ)

lemma shift_limit : Tendsto (fun i => log (b.scaleMark (c i))) l (𝓝 0) := by
  simpa only [sqrt_one,log_one] using! (b.rate_limit c D).sqrt.log (by norm_num)

variable (Q : Tendsto (fun i => (c i).q) l (𝓝 b.q))
    {s : ℝ} {r : ι → ℝ} {z : RealLaw} {y : ι → RealLaw}
    (H : Split s b.a z) (m : s < 1) (J : ∀ i, Split (r i) (c i).a (y i))
    (S : Tendsto r l (𝓝 s)) (Y : Tendsto (fun i => logLaw (y i)) l (𝓝 (logLaw z)))
include Q H m J S Y

theorem anchored_tracks (δ : ℝ) (p : 0 < δ) :
    ∀ᶠ i in l, b.Tracks (b.anchored (c i)) δ := by
  let hs : s ∈ Ioc (0:ℝ) 1 := ⟨H.pos,H.le⟩
  have k : 0 < b.cost := by unfold cost; have := b.dp; positivity
  let e := δ/b.cost
  have h : 0 < e := div_pos p k
  have R := b.rate_limit c D
  have E := R.mul S
  have F := R.mul Q
  rw [one_mul] at E F
  have A := ((E.sub_const s).abs.const_mul 2).add (b.shift_limit c D).abs
  rw [sub_self,abs_zero,mul_zero,zero_add] at A
  filter_upwards [E.eventually (Ioo_mem_nhds H.pos m),
    A.eventually (gt_mem_nhds (half_pos h)),F.eventually (b.price_near h),
    Y.eventually (weak_close hs _ (half_pos h))] with i w a q j
  have u : b.rate (c i)*r i ∈ Ioc (0:ℝ) 1 := ⟨w.1,w.2.le⟩
  rw [full_eq hs H] at j
  have v : Close (b.adjusted (c i) u (y i)).law b.a.law e := Close.mono (retuned u hs (log (b.scaleMark (c i))) j)
    ((add_le_add a.le (le_refl (e/2))).trans_eq (add_halves e))
  rw [b.anchored_eq (c i) (J i) u]
  have T := b.tracks_insert (full_nn u _) q.1 v h.le q.2
  rwa [show b.cost*e = δ from mul_div_cancel₀ _ k.ne'] at T

theorem moving_response {f : ι → C1}
    (F : ∀ i, (c i).probe.system 1 (f i) = (c i).probe.forcing) :
    ∃ k : C1, b.probe.system 1 k = b.probe.forcing ∧
      Tendsto (fun i => (f i).val) l (𝓝 k.val) := by
  have R := ((b.rate_limit c D).inv₀ one_ne_zero).const_sub 1
  rw [inv_one,sub_self] at R
  obtain ⟨k,K,V⟩ := b.variable_response (fun i => b.anchored (c i))
    (b.anchored_tracks c D Q H m J S Y) R
    (f := fun i => (f i).shift (log (b.scaleMark (c i))))
    (.of_forall fun i => b.shifted_system (c i) (F i))
  exact ⟨k,K,undo_shift (b.shift_limit c D) V⟩

end SparseLaw.Slope.LogInsert.Base
