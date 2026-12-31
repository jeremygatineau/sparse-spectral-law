module

public import SparseLaw.Slightly.Flow
public import SparseLaw.Slightly.Logistic
public import SparseLaw.Slightly.Profile

@[expose] public section


/-! # The profile is below two

Couple the fixed law ν with the logistic law, by the same choices of the operations and of the lengths S
(`exists_pair`). Let ζ be the logarithm of the second component. At a vertex with the inputs a, y, b let the
flow be p_a, p_b and p_y = p_a + p_b ≤ 1. Then

  p_a (ζ_a - min(ζ_y,-ζ_b)) + p_b (ζ_b - min(ζ_y,-ζ_a)) + p_y (ζ_y - max(ζ_a,ζ_b)) ≤ (ζ_y + min(ζ_a,ζ_b))⁺,

with equality for the flow 1{ζ_in + ζ_out > 0} if ζ_a ≠ ζ_b (`trade`). So the mean of the left side is at
most as large for the flow p = XX'/(1+XX') of the first component as for this flow. By `Pair.flow` it is the
mean of p for two independent samples. Hence E[XX'/(1+XX')] < P(ζ + ζ' > 0) = 1/2 and G < 2 (`G_lt_two`). -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace SparseLaw.Slightly

/-- **The inequality at a vertex** on the logarithmic scale. -/
private lemma trade {a b y p q : ℝ} (h : a ≠ b) (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p + q ≤ 1) :
    p*(a - min y (-b)) + q*(b - min y (-a)) + (p+q)*(y - max a b) ≤
      (if 0 < a + min y (-b) then 1 else 0)*(a - min y (-b)) +
          (if 0 < b + min y (-a) then 1 else 0)*(b - min y (-a)) +
        (if 0 < y + max a b then 1 else 0)*(y - max a b) := by
  have key {a b p q : ℝ} (h : a < b) (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p + q ≤ 1) :
      p*(a - min y (-b)) + q*(b - min y (-a)) + (p+q)*(y - max a b) ≤
      (if 0 < a + min y (-b) then 1 else 0)*(a - min y (-b)) +
          (if 0 < b + min y (-a) then 1 else 0)*(b - min y (-a)) +
        (if 0 < y + max a b then 1 else 0)*(y - max a b) := by
    have n : ¬ 0 < a + min y (-b) := by have := min_le_right y (-b); linarith
    rw [max_eq_right h.le, ite_eq_right n]
    rcases le_total (y+b) 0 with h1 | h1
    · have h2 : y + a ≤ 0 := by linarith
      rw [min_eq_left (by linarith : y ≤ -b), min_eq_left (by linarith : y ≤ -a),
          ite_eq_right (by linarith : ¬ 0 < b + y),
        ite_eq_right (by linarith : ¬ 0 < y + b)]
      nlinarith
    · rw [min_eq_right (by linarith : -b ≤ y)]
      rcases le_total (y+a) 0 with h2 | h2
      · rw [min_eq_left (by linarith : y ≤ -a)]
        rcases eq_or_lt_of_le h1 with h3 | h3
        · rw [ite_eq_right (by linarith : ¬ 0 < b + y), ite_eq_right (by linarith : ¬ 0 < y + b)]; nlinarith
        · rw [ite_eq_left (by linarith : 0 < b + y), ite_eq_left (by linarith : 0 < y + b)]; nlinarith
      · rw [min_eq_right (by linarith : -a ≤ y), ite_eq_left (by linarith : 0 < b + -a),
          ite_eq_left (by linarith : 0 < y + b)]
        nlinarith [mul_nonneg hp (sub_nonneg.2 h.le)]
  rcases lt_or_gt_of_ne h with h | h
  · exact key h hp hq hs
  · have := key h hq hp (by linarith)
    rw [max_comm b a] at this
    linarith

/-- The flow of the first component. -/
def p1 (z : Two × Two) : ℝ := fl z.1.1 z.2.1

/-- The flow of the second component. -/
def p2 (z : Two × Two) : ℝ := (Ioi 1).indicator (1 : ℝ≥0∞ → ℝ) (z.1.2*z.2.2)

lemma set_meas : MeasurableSet {z : Two | 1 < z.1*z.2} :=
    measurableSet_lt measurable_const (measurable_fst.mul measurable_snd)

variable {c : ℝ} {ν : Measure ℝ≥0∞} {π : Measure Two}

lemma sym1 : Sym c 1 p1 where
  meas := fl_meas.comp (by fun_prop : Measurable fun z : Two × Two => (z.1.1, z.2.1))
  nonneg _ := (fl_mem _ _).1
  le_one _ := (fl_mem _ _).2
  move s I O := by simp only [p1, lift2, fl, flow, ENNReal.toReal_mul]; rw [mul_left_comm, ← mul_assoc]
  swap I O := by simp only [p1, fl, flow]; rw [mul_comm]

lemma sym2 : Sym c 1 p2 where
  meas := (measurable_one.indicator measurableSet_Ioi).comp
      (by fun_prop : Measurable fun z : Two × Two => z.1.2*z.2.2)
  nonneg _ := indicator_nonneg (fun _ _ => zero_le_one) _
  le_one _ := indicator_le_self' (f := fun _ => (1:ℝ)) (fun _ _ => zero_le_one) _
  move s I O := by simp only [p2, lift2]; rw [mul_left_comm, ← mul_assoc]
  swap I O := by simp only [p2]; rw [mul_comm]

lemma lg_max {X Y : ℝ≥0∞} (hX : X ≠ 0 ∧ X ≠ ∞) (hY : Y ≠ 0 ∧ Y ≠ ∞) : lg (max X Y) = max (lg X) (lg Y) := by
  rw [lg, ENNReal.toReal_max hX.2 hY.2]
  exact Real.strictMonoOn_log.monotoneOn.map_max (ENNReal.toReal_pos hX.1 hX.2) (ENNReal.toReal_pos hY.1 hY.2)

lemma lg_min {X Y : ℝ≥0∞} (hX : X ≠ 0 ∧ X ≠ ∞) (hY : Y ≠ 0 ∧ Y ≠ ∞) : lg (min X Y⁻¹) = min (lg X) (-lg Y) := by
  rw [lg, ENNReal.toReal_min hX.2 (ENNReal.inv_ne_top.2 hY.1), ENNReal.toReal_inv, lg, lg, ← Real.log_inv]
  exact Real.strictMonoOn_log.monotoneOn.map_min (ENNReal.toReal_pos hX.1 hX.2)
      (inv_pos.2 (ENNReal.toReal_pos hY.1 hY.2))

/-- The second flow in terms of the logarithms. -/
lemma p2_eq {I O : Two} (hI : I.2 ≠ 0 ∧ I.2 ≠ ∞) (hO : O.2 ≠ 0 ∧ O.2 ≠ ∞) :
    p2 (I, O) = if 0 < lg I.2 + lg O.2 then 1 else 0 := by
  have a := ENNReal.toReal_pos hI.1 hI.2
  have b := ENNReal.toReal_pos hO.1 hO.2
  have e : 1 < I.2*O.2 ↔ 0 < lg I.2 + lg O.2 := by
    rw [lg, lg, ← Real.log_mul a.ne' b.ne', Real.log_pos_iff (by positivity), ← ENNReal.toReal_mul,
        ← ENNReal.toReal_one,
      ENNReal.toReal_lt_toReal ENNReal.one_ne_top (ENNReal.mul_ne_top hI.2 hO.2)]
  simp only [p2, indicator, mem_Ioi, e, Pi.one_apply]

lemma flows {a b y : ℝ≥0∞} (ha : a ≠ 0 ∧ a ≠ ∞) (hb : b ≠ 0 ∧ b ≠ ∞) (hy : y ≠ 0 ∧ y ≠ ∞) :
    fl y (a+b) = fl a (har y b) + fl b (har y a) ∧ fl y (a+b) ≤ 1 := by
  refine ⟨?_, (fl_mem _ _).2⟩
  have a0 := ENNReal.toReal_pos ha.1 ha.2
  have b0 := ENNReal.toReal_pos hb.1 hb.2
  have y0 := ENNReal.toReal_pos hy.1 hy.2
  rw [fl, fl, fl, har_real hy.1 hy.2 hb.2, har_real hy.1 hy.2 ha.2, ENNReal.toReal_add ha.2 hb.2]
  generalize a.toReal = a, b.toReal = b, y.toReal = y at *
  unfold flow
  have e1 : a*(y/(1+y*b))/(1+a*(y/(1+y*b))) = a*y/(1+y*(a+b)) := by field_simp; ring
  have e2 : b*(y/(1+y*a))/(1+b*(y/(1+y*a))) = b*y/(1+y*(a+b)) := by field_simp; ring
  rw [e1, e2]; field_simp

private def Better (A : Prop) (u v : ℝ) := u ≤ v ∧ (A → u < v)

private lemma better_mean {α : Type} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (i : Integrable f μ) (j : Integrable g μ) {A : Set α} (p : μ A ≠ 0)
    (h : ∀ᵐ z ∂μ, Better (z ∈ A) (f z) (g z)) :
    (∫ z, f z ∂μ) < ∫ z, g z ∂μ := by
  refine (integral_mono_ae i j (h.mono fun _ k => k.1)).lt_of_ne fun e => ?_
  have z := (integral_eq_zero_iff_of_nonneg_ae (f := fun x => g x - f x)
    (h.mono fun _ k => sub_nonneg.mpr k.1) (j.sub i)).mp (by rw [integral_sub j i, e, sub_self])
  exact p (measure_eq_zero_iff_ae_notMem.mpr ((h.and z).mono fun _ k ha =>
    (k.1.2 ha).ne (sub_eq_zero.mp k.2).symm))

private lemma fl_har_pos {a b y : ℝ≥0∞} (ha : a ≠ 0 ∧ a ≠ ∞)
    (hb : b ≠ 0 ∧ b ≠ ∞) (hy : y ≠ 0 ∧ y ≠ ∞) : 0 < fl a (har y b) := by
  rw [fl, flow, har_real hy.1 hy.2 hb.2]
  have := ENNReal.toReal_pos ha.1 ha.2
  have := ENNReal.toReal_pos hy.1 hy.2
  positivity

/-- The mean flow is strictly below 1/2. -/
theorem Fixed.flow_lt (h : Fixed c ν) : ∫ z, fl z.1 z.2 ∂ν.prod ν < 1/2 := by
  have := h.prob
  obtain ⟨π, P, e, e'⟩ :=
      exists_pair (c := c) (c' := 1) cubic_cont trop_cont (by rw [mix1_cubic]; exact h.eq) logistic_fixed
  have := P.prob
  have mu b := (cubic_cont b).measurable
  have mv b := (trop_cont b).measurable
  have t : Tame (π.map Prod.fst) := e ▸ h.tame
  have t' : Tame (π.map Prod.snd) := e' ▸ logistic_tame
  obtain ⟨n, -, -⟩ := tame_pair t t'
  obtain ⟨i1, z1⟩ := P.flow mu mv t t' sym1
  obtain ⟨i2, z2⟩ := P.flow mu mv t t' sym2
  have ml : Measurable fun z : Two × Two => lg z.1.2 - lg z.2.2 :=
      (lg_meas.comp measurable_fst.snd).sub (lg_meas.comp measurable_snd.snd)
  obtain ⟨I1, Z1⟩ := vertex_mean mu mv ((sym1 (c := c)).meas.mul ml) i1
  obtain ⟨I2, Z2⟩ := vertex_mean mu mv ((sym2 (c := c)).meas.mul ml) i2
  -- the values at two legs differ
  have ne : ∀ᵐ z ∂π.prod (π.prod π), z.1.2 ≠ z.2.2.2 := by
    have m : MeasurableSet {w : Two × Two | w.1.2 ≠ w.2.2} :=
        (measurableSet_eq_fun measurable_fst.snd measurable_snd.snd).compl
    have a : ∀ᵐ w ∂π.prod π, w.1.2 ≠ w.2.2 := (Measure.ae_prod_iff_ae_ae m).2 (.of_forall fun w => by
      have l : logistic {w.2} = 0 := measure_singleton _
      rw [← e', Measure.map_apply measurable_snd (measurableSet_singleton _)] at l
      exact (measure_eq_zero_iff_ae_notMem.1 l).mono fun v hv h => hv h.symm)
    exact ((MeasurePreserving.id π).prod (measurePreserving_snd (μ := π) (ν := π))).quasiMeasurePreserving.ae a
  let A : Set Two := Prod.snd ⁻¹' Iic 1
  have pos : π A ≠ 0 := by
    unfold A
    rw [← Measure.map_apply measurable_snd measurableSet_Iic, e', ← ENNReal.ofReal_one,
      logistic_Iic (by norm_num)]
    norm_num
  have box : π.prod (π.prod π) (A ×ˢ (A ×ˢ A)) ≠ 0 := by
    rw [Measure.prod_prod, Measure.prod_prod]
    exact mul_ne_zero pos (mul_ne_zero pos pos)
  have key := better_mean I1 I2 box (by
    have a := (Measure.quasiMeasurePreserving_fst (μ := π) (ν := π.prod π)).ae n
    have q := (Measure.quasiMeasurePreserving_fst (μ := π) (ν := π)).ae n
    have q' := (Measure.quasiMeasurePreserving_snd (μ := π) (ν := π)).ae n
    have b := (Measure.quasiMeasurePreserving_snd (μ := π) (ν := π.prod π)).ae (q.and q')
    filter_upwards [a, b, ne] with ⟨a, y, b⟩ ⟨a1, a2⟩ ⟨⟨y1, y2⟩, ⟨b1, b2⟩⟩ hne
    obtain ⟨f1, f2⟩ := flows a1 b1 y1
    have la : lg a.2 ≠ lg b.2 := fun h => hne ((ENNReal.toReal_eq_toReal_iff' a2.2 b2.2).1
      (Real.log_injOn_pos (ENNReal.toReal_pos a2.1 a2.2) (ENNReal.toReal_pos b2.1 b2.2) h))
    have T := trade (y := lg y.2) la (fl_mem a.1 (har y.1 b.1)).1 (fl_mem b.1 (har y.1 a.1)).1 (f1 ▸ f2)
    have nz {X Y : ℝ≥0∞} (hX : X ≠ 0 ∧ X ≠ ∞) (hY : Y ≠ 0 ∧ Y ≠ ∞) : min X Y⁻¹ ≠ 0 ∧ min X Y⁻¹ ≠ ∞ :=
      ⟨(lt_min (pos_iff_ne_zero.2 hX.1) (ENNReal.inv_pos.2 hY.2)).ne', (min_lt_of_left_lt hX.2.lt_top).ne⟩
    have nm : max a.2 b.2 ≠ 0 ∧ max a.2 b.2 ≠ ∞ :=
      ⟨((pos_iff_ne_zero.2 a2.1).trans_le (le_max_left _ _)).ne', (max_lt a2.2.lt_top b2.2.lt_top).ne⟩
    change Better ((a,y,b) ∈ A ×ˢ (A ×ˢ A)) (p1 (a, both cubic trop false (y, b)) * (lg a.2 - lg (min y.2 b.2⁻¹)) +
      p1 (b, both cubic trop false (y, a)) * (lg b.2 - lg (min y.2 a.2⁻¹)) +
      p1 (y, both cubic trop true (a, b)) * (lg y.2 - lg (max a.2 b.2)))
      (p2 (a, both cubic trop false (y, b)) * (lg a.2 - lg (min y.2 b.2⁻¹)) +
      p2 (b, both cubic trop false (y, a)) * (lg b.2 - lg (min y.2 a.2⁻¹)) +
      p2 (y, both cubic trop true (a, b)) * (lg y.2 - lg (max a.2 b.2)))
    rw [p2_eq a2 (nz y2 b2), p2_eq b2 (nz y2 a2), p2_eq y2 nm]
    change Better _ (fl a.1 (har y.1 b.1) * _ + fl b.1 (har y.1 a.1) * _ + fl y.1 (a.1+b.1) * _)
      ((if 0 < lg a.2 + lg (min y.2 b.2⁻¹) then 1 else 0) * _ +
          (if 0 < lg b.2 + lg (min y.2 a.2⁻¹) then 1 else 0) * _ +
        (if 0 < lg y.2 + lg (max a.2 b.2) then 1 else 0) * _)
    rw [f1, lg_min y2 b2, lg_min y2 a2, lg_max a2 b2]
    refine ⟨T, ?_⟩
    rintro ⟨ha, hy, hb⟩
    have neg {z : Two} (hz : z ∈ A) : lg z.2 ≤ 0 :=
      Real.log_nonpos (by positivity) (ENNReal.toReal_le_of_le_ofReal (by norm_num)
        (by simpa using (show z.2 ≤ 1 from hz)))
    have na := neg ha
    have nb := neg hb
    have ny := neg hy
    rw [min_eq_left (by linarith : lg y.2 ≤ -lg b.2), min_eq_left (by linarith : lg y.2 ≤ -lg a.2),
      ite_eq_right (by linarith : ¬ 0 < lg a.2 + lg y.2), ite_eq_right (by linarith : ¬ 0 < lg b.2 + lg y.2),
      ite_eq_right (by linarith [max_le na nb] : ¬ 0 < lg y.2 + max (lg a.2) (lg b.2))]
    rcases lt_or_gt_of_ne la with l | l
    · rw [max_eq_right l.le]
      nlinarith [mul_pos (fl_har_pos a1 b1 y1) (sub_pos.mpr l)]
    · rw [max_eq_left l.le]
      nlinarith [mul_pos (fl_har_pos b1 a1 y1) (sub_pos.mpr l)])
  have key := Z1.symm.trans_lt (key.trans_eq Z2)
  have k1 : ∫ z, p1 z ∂π.prod π = ∫ z, fl z.1 z.2 ∂ν.prod ν := by
    rw [← e, Measure.map_prod_map _ _ measurable_fst measurable_fst,
      integral_map (by fun_prop) fl_meas.aestronglyMeasurable]
    rfl
  have k2 : ∫ z, p2 z ∂π.prod π = 1/2 := by
    have : ∫ z, {z : Two | 1 < z.1*z.2}.indicator (1 : Two → ℝ) z ∂logistic.prod logistic = 1/2 := by
      rw [integral_indicator_one set_meas, measureReal_def, logistic_half,
          ENNReal.toReal_ofReal (by norm_num)]
    rw [← this, ← e', Measure.map_prod_map _ _ measurable_snd measurable_snd,
      integral_map (by fun_prop) (measurable_one.indicator set_meas).aestronglyMeasurable]
    rfl
  change 3 * ∫ z, p1 z * (lg z.1.2 - lg z.2.2) ∂π.prod (mix2 cubic trop π) <
    3 * ∫ z, p2 z * (lg z.1.2 - lg z.2.2) ∂π.prod (mix2 cubic trop π) at key
  rw [z1, z2, k1, k2] at key
  linarith

theorem Fixed.flow_le (h : Fixed c ν) : ∫ z, fl z.1 z.2 ∂ν.prod ν ≤ 1/2 := h.flow_lt.le

/-- **The profile stays strictly below two at every finite parameter.** -/
theorem G_lt_two {x : ℝ} (hx : 0 < x) : G x < 2 := by
  have := (fix_fixed hx).flow_lt
  unfold G; linarith

theorem G_le_two {x : ℝ} (hx : 0 < x) : G x ≤ 2 := (G_lt_two hx).le

end SparseLaw.Slightly
