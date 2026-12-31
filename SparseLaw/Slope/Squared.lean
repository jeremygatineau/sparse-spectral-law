module

public import SparseLaw.Slope.Response
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Strict loss for the differentiated response on the full lists

The squared weights have a continuous strict deficit at the harmonic
function. On a compact interval this absorbs a fixed positive multiple
of W. Off the interval use the drift of W itself.
-/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert.Base
variable (b : Base) {t : ℝ}
local notation "E" => ENNReal.ofReal

def J (t : ℝ) (z : ℝ × ℝ) :=
  b.d*same b.d b.q 1 z.1 z.2 t ^ 2 * (b.h (b.plus t z).1).toReal +
  b.d*cross b.d b.q 1 z.1 z.2 t ^ 2 * (b.h (b.minus t z).1).toReal

def deficit (t : ℝ) := (b.h t).toReal - ∫ z, b.J t z ∂b.pair

lemma J_meas (t : ℝ) : Measurable (b.J t) := by
  unfold J
  exact ((show Measurable (fun z : ℝ × ℝ => b.d*same b.d b.q 1 z.1 z.2 t ^ 2) by
    unfold same Q V; fun_prop).mul (b.hm.comp (b.mp t).fst).ennreal_toReal).add
      ((show Measurable (fun z : ℝ × ℝ => b.d*cross b.d b.q 1 z.1 z.2 t ^ 2) by
        unfold cross Q V; fun_prop).mul (b.hm.comp (b.mm t).fst).ennreal_toReal)

lemma h_le (ht : 0 ≤ t) : (b.h t).toReal ≤ b.d :=
  ENNReal.toReal_le_of_le_ofReal b.d.coe_nonneg (H_bound b.dp b.law.nonneg ht)

lemma J_range (ht : 0 < t) : ∀ᵐ z ∂b.pair, b.J t z ∈ Icc (0:ℝ) ((b.d:ℝ)^2) := by
  have hd := b.dp
  have hq := b.hq
  filter_upwards [b.nn] with z hz
  obtain ⟨i,j⟩ := hz
  have a := b.h_le (show 0 ≤ (b.plus t z).1 by unfold plus A Q V; dsimp; positivity)
  have v := b.h_le (show 0 ≤ (b.minus t z).1 by unfold minus B Q V; dsimp; positivity)
  obtain ⟨c,r,e,w⟩ := weights hd hq zero_le_one i j ht
  unfold J
  refine ⟨by positivity,?_⟩
  refine (add_le_add (mul_le_mul_of_nonneg_left a (by positivity))
    (mul_le_mul_of_nonneg_left v (by positivity))).trans ?_
  have l : same b.d b.q 1 z.1 z.2 t ^ 2 + cross b.d b.q 1 z.1 z.2 t ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg c.le r]
  linarith only [mul_le_mul_of_nonneg_left l (sq_nonneg (b.d:ℝ))]

lemma J_int (ht : 0 < t) : Integrable (b.J t) b.pair :=
  .of_bound (b.J_meas t).aestronglyMeasurable _ ((b.J_range ht).mono fun _ h =>
    (Real.norm_of_nonneg h.1).trans_le h.2)

lemma deficit_pos (ht : 0 < t) : 0 < b.deficit t := by
  have hd := b.dp
  have hq := b.hq
  have e : (fun z => E (b.J t z)) =ᵐ[b.pair] action b.d b.q b.a t 2 := by
    filter_upwards [b.nn] with z hz
    obtain ⟨i,j⟩ := hz
    have a := b.hf (show 0 ≤ (b.plus t z).1 by unfold plus A Q V; dsimp; positivity)
    have v := b.hf (show 0 ≤ (b.minus t z).1 by unfold minus B Q V; dsimp; positivity)
    rw [J,ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity : 0 ≤ b.d*same b.d b.q 1 z.1 z.2 t ^ 2),
      ENNReal.ofReal_mul (by positivity : 0 ≤ b.d*cross b.d b.q 1 z.1 z.2 t ^ 2),
      ENNReal.ofReal_toReal a,ENNReal.ofReal_toReal v]
    rfl
  have u : (∫⁻ z, E (b.J t z) ∂b.pair) < b.h t :=
    (lintegral_congr_ae e).trans_lt (poisson_strict hd hq b.law.nonneg ht b.fixed b.active)
  apply sub_pos.mpr
  rw [integral_eq_lintegral_of_nonneg_ae ((b.J_range ht).mono fun _ h => h.1)
    (b.J_meas t).aestronglyMeasurable]
  exact (ENNReal.toReal_lt_toReal (u.trans_le le_top).ne (b.hf ht.le)).mpr u

lemma deficit_cont : ContinuousOn b.deficit (Ioi 0) := by
  apply b.h_cont.sub
  intro t (ht : 0 < t)
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (b.d:ℝ)^2)
    (.of_forall fun _ => (b.J_meas _).aestronglyMeasurable)
    (eventually_mem_nhdsWithin.mono fun x hx => (b.J_range hx).mono fun _ h =>
      (Real.norm_of_nonneg h.1).trans_le h.2) (integrable_const _) ?_
  filter_upwards [b.nn] with z hz
  obtain ⟨i,j⟩ := hz
  have hd := b.dp
  have hq := b.hq
  have pa : 0 < (b.plus t z).1 := by unfold plus A Q V; dsimp; positivity
  have CA : ContinuousAt (fun u => (b.h (b.plus u z).1).toReal) t :=
    (b.h_cont.continuousAt (Ioi_mem_nhds pa)).comp (f := fun u => (b.plus u z).1)
      (by unfold plus A Q V; dsimp; fun_prop (disch := positivity))
  have CB : ContinuousAt (fun u => (b.h (b.minus u z).1).toReal) t := by
    rcases j.eq_or_lt with e|p
    · simp only [minus,B,← e,zero_div]
      exact continuousAt_const
    have pb : 0 < (b.minus t z).1 := by unfold minus B Q V; dsimp; positivity
    exact (b.h_cont.continuousAt (Ioi_mem_nhds pb)).comp (f := fun u => (b.minus u z).1)
      (by unfold minus B Q V; dsimp; fun_prop (disch := positivity))
  have c : ContinuousAt (fun u => b.J u z) t := by
    unfold J
    apply ContinuousAt.add
    · have d : ContinuousAt (fun u => b.d*same b.d b.q 1 z.1 z.2 u ^ 2) t := by
        unfold same Q V; fun_prop (disch := positivity)
      exact d.mul CA
    · have d : ContinuousAt (fun u => b.d*cross b.d b.q 1 z.1 z.2 u ^ 2) t := by
        unfold cross Q V; fun_prop (disch := positivity)
      exact d.mul CB
  exact c.continuousWithinAt

theorem uniform_loss :
    ∃ M > 0, ∃ e > 0, ∃ δ > 0, ∀ t > 0,
      (∫ z, b.J t z ∂b.pair) + e*b.KW M t + δ ≤ (b.h t).toReal + e*W M t := by
  obtain ⟨M,m,θ,hθ,l,hl,u,lu,F⟩ := b.drift
  have sub : Icc l u ⊆ Ioi (0:ℝ) := fun _ h => hl.trans_le h.1
  obtain ⟨x,hx,small⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr lu) (b.deficit_cont.mono sub)
  have f := b.deficit_pos (sub hx)
  have hd := b.dp
  let e := b.deficit x/(2*(b.d*(1+M)))
  have he : 0 < e := by unfold e; positivity
  refine ⟨M,m,e,he,min (b.deficit x/2) (e*(1-θ)),lt_min (half_pos f)
    (mul_pos he (sub_pos.mpr hθ.2)),?_⟩
  intro t ht
  have a := (W_bounds m.le ht.le).1
  by_cases h : t ∈ Icc l u
  · have g : b.KW M t ≤ b.d*(1+M) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have i : Integrable (fun z => kernelW b.d b.q M t z.1 z.2) b.pair :=
        .of_bound (b.k_meas M t).aestronglyMeasurable _ (b.k_bound m.le ht)
      simpa using integral_mono_ae i (integrable_const (1+M))
        (b.nn.mono fun _ z => (kernelW_bounds hd b.hq z.1 z.2 ht m.le).2)
    have k : e*(2*(b.d*(1+M))) = b.deficit x := div_mul_cancel₀ _ (by positivity)
    have r : b.deficit x ≤ (b.h t).toReal - ∫ z, b.J t z ∂b.pair := small h
    linarith only [r,k,mul_le_mul_of_nonneg_left g he.le,mul_nonneg he.le (zero_le_one.trans a),
      min_le_left (b.deficit x/2) (e*(1-θ))]
  · have p := b.deficit_pos ht
    unfold deficit at p
    linarith only [p,mul_le_mul_of_nonneg_left (F t ht h) he.le,
      min_le_right (b.deficit x/2) (e*(1-θ)),
      mul_le_mul_of_nonneg_left a (mul_pos he (sub_pos.mpr hθ.2)).le]

end SparseLaw.Slope.LogInsert.Base
