module

public import SparseLaw.Slope.LengthGauge

@[expose] public section


/-! # Equal drift gaps at the two ends of the log line -/
open MeasureTheory Set Filter Topology Real
open scoped BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert.Skipped

def sameZero := {z : Residual | z.1.1 = 0}
def otherZero := {z : Residual | z.1.2 = 0}
lemma same_meas : MeasurableSet sameZero := measurableSet_eq_fun measurable_fst.fst measurable_const
lemma other_meas : MeasurableSet otherZero := measurableSet_eq_fun measurable_fst.snd measurable_const

structure Axes (P : Skipped) (a m : ℝ) : Prop where
  low : P.μ.real sameZero = a
  high : P.μ.real otherZero = a
  total : P.μ.real univ = m
  small : a < 1

variable {P : Skipped} {a m M : ℝ} (h : P.Axes a m) (p : 0 ≤ M)

lemma endpoints (P : Skipped) :
    Tendsto (P.branch.K (gauge p)) atBot (𝓝 (P.μ.real sameZero)) ∧
      Tendsto (P.branch.K (gauge p)) atTop (𝓝 (P.μ.real univ + M*P.μ.real otherZero)) := by
  have limit {l : Filter ℝ} [l.IsCountablyGenerated] (f : Residual → ℝ)
      (a : ∀ᵐ z ∂P.μ, Tendsto (fun u => P.eval 1 (gauge p) u z) l (𝓝 (f z))) :
      Tendsto (P.branch.K (gauge p)) l (𝓝 (∫ z, f z ∂P.μ)) := by
    rw [show P.branch.K (gauge p) = fun u => P.action 1 (gauge p) u from funext (P.one _)]
    unfold action
    exact tendsto_integral_filter_of_dominated_convergence (fun _ => ‖gauge p‖+‖gauge p‖)
      (.of_forall fun u => (P.meval 1 _ u).aestronglyMeasurable)
      (.of_forall fun u => P.valid.mono fun _ v => P.eval_bound _ _ u v.1 v.2.1)
      (integrable_const _) a
  constructor
  · rw [← integral_indicator_one same_meas]
    apply limit
    filter_upwards [P.valid] with z v
    have eq : sameZero.indicator (1 : Residual → ℝ) z = if z.1.1 = 0 then 1 else 0 := by
      by_cases t : z.1.1 = 0 <;> simp [sameZero,t]
    rw [eq]
    exact P.low_gauge p v.1 v.2.1 v.2.2
  let g := otherZero.indicator (fun _ => (1:ℝ))
  have i : Integrable g P.μ := (integrable_const _).indicator other_meas
  have eq : (∫ z, 1+M*g z ∂P.μ) = P.μ.real univ + M*P.μ.real otherZero := by
    rw [integral_add (integrable_const _) (i.const_mul _),integral_const_mul,
      integral_const,smul_eq_mul,mul_one]
    exact congrArg (fun x => P.μ.real univ+M*x) (integral_indicator_one other_meas)
  rw [← eq]
  apply limit
  filter_upwards [P.valid] with z v
  have e : 1+M*g z = if z.1.2 = 0 then 1+M else 1 := by
    by_cases k : z.1.2 = 0 <;> simp [g,otherZero,k]
  rw [e]
  exact P.high_gauge p v.1 v.2.1 v.2.2

include h in
lemma Axes.nonneg : 0 ≤ (m-a)/(1-a) := by
  have t : a ≤ m := by
    rw [← h.low,← h.total]
    exact measureReal_mono (subset_univ _)
  exact div_nonneg (sub_nonneg.mpr t) (sub_nonneg.mpr h.small.le)

include h in
theorem Axes.drift_gap {δ : ℝ} (d : 0 < δ) (j : δ < 1-a) (e : M = (m-a)/(1-a)) :
    ∃ D : P.branch.Drift, D.W = gauge (show 0 ≤ M from e.symm ▸ h.nonneg) ∧
      D.δ = δ ∧ ∃ x y, D.I = Icc x y := by
  have b : 0 ≤ M := e.symm ▸ h.nonneg
  obtain ⟨low,high⟩ := endpoints b P
  rw [h.low] at low
  rw [h.total,h.high] at high
  have l : Tendsto (fun u => gauge b u) atBot (𝓝 1) := by
    change Tendsto (W M ∘ exp) atBot (𝓝 1)
    simpa only [W_zero] using ((W_cont le_rfl M).tendsto.comp Real.tendsto_exp_atBot)
  have r : Tendsto (fun u => gauge b u) atTop (𝓝 (1+M)) := (W_top M).comp tendsto_exp_atTop
  have w := r.sub high
  have q := sub_pos.mpr h.small
  have t : M*(1-a) = m-a := (eq_div_iff q.ne').mp e
  rw [show 1+M-(m+M*a)=1-a by linarith only [t]] at w
  obtain ⟨x,i⟩ := eventually_atBot.mp ((l.sub low).eventually (lt_mem_nhds j))
  obtain ⟨y,j⟩ := eventually_atTop.mp (w.eventually (lt_mem_nhds j))
  refine ⟨⟨gauge b,Icc x (max x y),δ,isCompact_Icc,nonempty_Icc.mpr (le_max_left _ _),
    d,fun u => (W_bounds b (exp_pos u).le).1,?_⟩,rfl,rfl,x,max x y,rfl⟩
  intro u o
  rcases not_and_or.mp o with v|v
  · linarith only [i u (not_le.mp v).le]
  · linarith only [j u ((le_max_right _ _).trans (not_le.mp v).le)]

include h in
theorem Axes.drift (e : M = (m-a)/(1-a)) :
    ∃ D : P.branch.Drift, D.W = gauge (show 0 ≤ M from e.symm ▸ h.nonneg) ∧
      D.δ = (1-a)/2 := by
  have t := sub_pos.mpr h.small
  obtain ⟨D,w,g,_⟩ := h.drift_gap (half_pos t) (half_lt_self t) e
  exact ⟨D,w,g⟩

end SparseLaw.Slope.LogInsert.Skipped
