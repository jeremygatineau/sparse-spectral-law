module

public import SparseLaw.Slope.PoissonComparison

@[expose] public section


/-! # Error tending to zero for every supercritical residual reading -/
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert.Lists
open PoissonLaw Survival Skipped Slightly
variable {D : ℕ → Lists} {L : Lists}

lemma rel_eventually {f : ℕ → ℝ} {x e : ℝ} (p : 0 < e) (l : 0 < x)
    (h : ∀ n, 0 < f n) (t : Tendsto f atTop (𝓝 x)) :
    ∀ᶠ n in atTop, Rel e (f n) x := by
  filter_upwards [(t.log l.ne').eventually (Metric.ball_mem_nhds _ p)] with n q
  have b : |log (f n)-log x| ≤ e := by simpa [Real.dist_eq] using q.le
  simpa only [exp_log (h n),exp_log l] using Rel.exp_pair b

variable {z : ℕ → RealLaw} (b : ∀ n, ∀ᵐ x ∂(z n).law, 0 < x)
    (d : Tendsto (fun n => ((D n).d:ℝ)) atTop (𝓝 L.d))
    (q : Tendsto (fun n => (D n).q) atTop (𝓝 L.q))
    (s : Tendsto (fun n => (D n).s) atTop (𝓝 L.s))
    (y : Tendsto (fun n => logLaw (D n).z) atTop (𝓝 (logLaw L.z)))
    (v : Tendsto (fun n => logLaw (z n)) atTop (𝓝 (logLaw L.z)))

include d s y v in
theorem sums_near {e : ℝ} (p : 0 < e) :
    ∀ᶠ n in atTop, ∀ t, Close ((D n).atPoint (b n) t).inputs L.inputs e := by
  have j := mul_pos L.dp L.hs
  let δ := e/2/(L.d*L.s)
  have dp : 0 < δ := div_pos (half_pos p) j
  have k := (d.mul s).div_const (L.d:ℝ)
  rw [mul_div_cancel_left₀ _ L.dp.ne'] at k
  have r : L.s < 1 := sub_pos.mp (L.chi ▸ exp_pos _)
  have a := d.div_const (L.d:ℝ)
  rw [div_self L.dp.ne'] at a
  have i := (a.log one_ne_zero).abs.add (((d.mul s).sub_const (L.d*L.s)).abs.const_mul 2)
  rw [log_one,sub_self,abs_zero,mul_zero,add_zero] at i
  filter_upwards [y.eventually (weak_positive _ L.live dp),v.eventually (weak_positive _ L.live dp),
    k.eventually (gt_mem_nhds r),i.eventually (gt_mem_nhds (half_pos p))] with n h f w g t
  have u : Close _ _ _ := Close.segment (a := (D n).z) (c := z n)
    ((D n).live.mono fun _ l => l.le) ((b n).mono fun _ l => l.le)
    (h _ (D n).live rfl) (f _ (b n) rfl) t
  apply Close.mono (((D n).atPoint (b n) t).sum_cost L u w.le)
  change |log (((D n).d:ℝ)/L.d)| + (2*|(D n).d*(D n).s-L.d*L.s|+L.d*L.s*δ) ≤ e
  rw [← add_assoc,show L.d*L.s*δ = e/2 from mul_div_cancel₀ _ j.ne']
  exact (add_le_add g.le le_rfl).trans_eq (add_halves _)

include d q s y v in
theorem approach {e : ℝ} (p : 0 < e) :
    ∀ᶠ n in atTop, ∀ t, ((D n).atPoint (b n) t).Near L e := by
  have r : Tendsto (fun n => (D n).r) atTop (𝓝 L.r) := d.mul ((s.const_sub 1).pow 2)
  have a : Tendsto (fun n => (D n).scale) atTop (𝓝 L.scale) :=
    d.div (r.const_sub 1) (sub_pos.mpr L.lt).ne'
  have u := gain_limit d q r
  filter_upwards [sums_near b d s y v p,u.eventually (weak_positive _ L.gain_pos p),
    rel_eventually p L.dp (fun n => (D n).dp) d,rel_eventually p L.hq (fun n => (D n).hq) q,
    a.eventually (Metric.ball_mem_nhds _ p)] with n i j g w h t
  exact ⟨p.le,g,w,j _ (D n).gain_pos rfl,i t,by change |(D n).scale-L.scale| ≤ e; simpa [Real.dist_eq] using h.le⟩

structure Compared (Q P : Skipped) (e : ℝ) : Prop where
  readings : ∀ {A B : ℝ}, ∀ k : Reading A B,
    |(∫ z, k.run Q z ∂Q.μ)-(∫ z, k.run P z ∂P.μ)| ≤ B*e

include d q s y v in
theorem qualify {e : ℝ} (p : 0 < e) :
    ∀ᶠ n in atTop, ∀ t, Compared ((D n).atPoint (b n) t).data L.data e := by
  have a := L.sp
  have j : 0 < 1+4*L.scale := by positivity
  filter_upwards [approach b d q s y v (div_pos p j)] with n h t
  constructor
  intro A B k
  simpa only [mul_div_cancel₀ _ j.ne'] using k.comparison (h t)

end SparseLaw.Slope.LogInsert.Lists
