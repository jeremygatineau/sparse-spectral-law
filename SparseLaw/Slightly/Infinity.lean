module

public import SparseLaw.Slightly.Entropy
public import SparseLaw.Slightly.Upper

@[expose] public section


/-! # The profile at infinity

For x > 1 one has G(x) ≥ 2 - 4 log 3/(x-1) (`G_lower`), so G(x) → 2 as x → ∞ (`G_infinity`). Take the coupling
with the logistic law again, and exchange the roles of the two components. Let p be the flow of the fixed
law ν and let L be log(in) - log(out) for ν. At a vertex with p_0 = 1 - p_y the function L is log p_j(1-p_j)
- log p_0(1-p_0). For each corner k of the simplex

  log p_k(1-p_k) - Σ p_j log p_j(1-p_j) ≤ - Σ p_j log p_j ≤ log 3,

since p_k(1-p_k) ≤ 1 - max p_j. The flow of the logistic law is a corner at almost every vertex. Take the
mean over a vertex. By `Pair.flow` the difference of the two mean flows is at most log 3/(x-1), and the mean
flow of the logistic law is 1/2. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace SparseLaw.Slightly

/-- **The inequality at a vertex.** The flow (P,Q) is a corner. -/
private lemma vertex_corner {a b y P Q : ℝ} (ha : 0 < a) (hb : 0 < b) (hy : 0 < y)
    (h : (P = 1 ∧ Q = 0) ∨ (P = 0 ∧ Q = 1) ∨ (P = 0 ∧ Q = 0)) :
    P*(Real.log a - Real.log (y/(1+y*b))) + Q*(Real.log b - Real.log (y/(1+y*a))) +
        (P+Q)*(Real.log y - Real.log (a+b)) ≤
      flow a (y/(1+y*b))*(Real.log a - Real.log (y/(1+y*b))) + flow b
          (y/(1+y*a))*(Real.log b - Real.log (y/(1+y*a))) +
        flow y (a+b)*(Real.log y - Real.log (a+b)) + Real.log 3 := by
  have T : 0 < 1 + y*(a+b) := by positivity
  obtain ⟨p, hp⟩ : ∃ p, p = a*y/(1+y*(a+b)) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = b*y/(1+y*(a+b)) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = 1/(1+y*(a+b)) := ⟨_, rfl⟩
  have f1 : flow a (y/(1+y*b)) = p := by rw [hp]; unfold flow; field_simp; ring
  have f2 : flow b (y/(1+y*a)) = q := by rw [hq]; unfold flow; field_simp; ring
  have f3 : flow y (a+b) = p + q := by rw [hp, hq]; unfold flow; field_simp
  have p0 : 0 < p := by rw [hp]; positivity
  have q0 : 0 < q := by rw [hq]; positivity
  have r0 : 0 < r := by rw [hr]; positivity
  have s : p + q + r = 1 := by rw [hp, hq, hr]; field_simp; ring
  have l1 : Real.log a - Real.log (y/(1+y*b)) + (Real.log y - Real.log (a+b)) = Real.log
      (p*(1-p)) - Real.log (r*(1-r)) := by
    have e1 : p*(1-p) = a*y*(1+y*b)/(1+y*(a+b))^2 := by rw [hp]; field_simp; ring
    have e2 : r*(1-r) = y*(a+b)/(1+y*(a+b))^2 := by rw [hr]; field_simp; ring
    rw [e1, e2, Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    ring
  have l2 : Real.log b - Real.log (y/(1+y*a)) + (Real.log y - Real.log (a+b)) = Real.log
      (q*(1-q)) - Real.log (r*(1-r)) := by
    have e1 : q*(1-q) = b*y*(1+y*a)/(1+y*(a+b))^2 := by rw [hq]; field_simp; ring
    have e2 : r*(1-r) = y*(a+b)/(1+y*(a+b))^2 := by rw [hr]; field_simp; ring
    rw [e1, e2, Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    ring
  have ca := corner p0 q0 r0 s (s := p*(1-p)) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
  have cb := corner p0 q0 r0 s (s := q*(1-q)) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
  have cr := corner p0 q0 r0 s (s := r*(1-r)) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
  rw [f1, f2, f3]
  have k : p*(Real.log a - Real.log (y/(1+y*b))) + q*(Real.log b - Real.log (y/(1+y*a))) +
      (p+q)*(Real.log y - Real.log (a+b)) =
      p*Real.log (p*(1-p)) + q*Real.log (q*(1-q)) + r*Real.log (r*(1-r)) - Real.log (r*(1-r)) := by
    have : r = 1 - p - q := by linarith
    linear_combination p*l1 + q*l2 - Real.log (r*(1-r))*s
  rw [k]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith

/-- The logistic flow is a corner. -/
private lemma is_corner {a b y : ℝ} (h : a ≠ b) : ∃ P Q : ℝ,
    ((P = 1 ∧ Q = 0) ∨ (P = 0 ∧ Q = 1) ∨ (P = 0 ∧ Q = 0)) ∧
    (if 0 < a + min y (-b) then 1 else 0) = P ∧ (if 0 < b + min y (-a) then 1 else 0) = Q ∧
      (if 0 < y + max a b then 1 else 0) = P + Q := by
  refine ⟨_, _, ?_, rfl, rfl, ?_⟩
  all_goals
    rcases lt_or_gt_of_ne h with h | h
    · have n : ¬ 0 < a + min y (-b) := by have := min_le_right y (-b); linarith
      rw [ite_eq_right n]
      by_cases k : 0 < y + b
      · have : 0 < b + min y (-a) := by rcases min_choice y (-a) with e | e <;> rw [e] <;> linarith
        simp [this, max_eq_right h.le, k]
      · have : ¬ 0 < b + min y (-a) := by have := min_le_left y (-a); linarith
        simp [this, max_eq_right h.le, k]
    · have n : ¬ 0 < b + min y (-a) := by have := min_le_right y (-a); linarith
      rw [ite_eq_right n]
      by_cases k : 0 < y + a
      · have : 0 < a + min y (-b) := by rcases min_choice y (-b) with e | e <;> rw [e] <;> linarith
        simp [this, max_eq_left h.le, k]
      · have : ¬ 0 < a + min y (-b) := by have := min_le_left y (-b); linarith
        simp [this, max_eq_left h.le, k]

variable {c : ℝ} {ν : Measure ℝ≥0∞} {π : Measure Two}

/-- The flow of the second component. -/
private def r1 (z : Two × Two) : ℝ := fl z.1.2 z.2.2

/-- The flow of the first component. -/
private def r2 (z : Two × Two) : ℝ := (Ioi 1).indicator (1 : ℝ≥0∞ → ℝ) (z.1.1*z.2.1)

private lemma symr1 : Sym 1 c r1 where
  meas := fl_meas.comp (by fun_prop : Measurable fun z : Two × Two => (z.1.2, z.2.2))
  nonneg _ := (fl_mem _ _).1
  le_one _ := (fl_mem _ _).2
  move s I O := by simp only [r1, lift2, fl, flow, ENNReal.toReal_mul]; rw [mul_left_comm, ← mul_assoc]
  swap I O := by simp only [r1, fl, flow]; rw [mul_comm]

private lemma symr2 : Sym 1 c r2 where
  meas := (measurable_one.indicator measurableSet_Ioi).comp
      (by fun_prop : Measurable fun z : Two × Two => z.1.1*z.2.1)
  nonneg _ := indicator_nonneg (fun _ _ => zero_le_one) _
  le_one _ := indicator_le_self' (f := fun _ => (1:ℝ)) (fun _ _ => zero_le_one) _
  move s I O := by simp only [r2, lift2]; rw [mul_left_comm, ← mul_assoc]
  swap I O := by simp only [r2]; rw [mul_comm]

private lemma r2_eq {I O : Two} (hI : I.1 ≠ 0 ∧ I.1 ≠ ∞) (hO : O.1 ≠ 0 ∧ O.1 ≠ ∞) :
    r2 (I, O) = if 0 < lg I.1 + lg O.1 then 1 else 0 := p2_eq (I := (0, I.1)) (O := (0, O.1)) hI hO

/-- The mean flow is close to 1/2 for large c. -/
theorem Fixed.flow_ge (h : Fixed c ν) : c * (1/2 - ∫ z, fl z.1 z.2 ∂ν.prod ν) ≤ Real.log 3 := by
  have := h.prob
  obtain ⟨π, P, e', e⟩ := exists_pair (c := 1) (c' := c) trop_cont cubic_cont logistic_fixed
      (by rw [mix1_cubic]; exact h.eq)
  have := P.prob
  have mv b := (cubic_cont b).measurable
  have mu b := (trop_cont b).measurable
  have t' : Tame (π.map Prod.snd) := e ▸ h.tame
  have t : Tame (π.map Prod.fst) := e' ▸ logistic_tame
  obtain ⟨n, -, -⟩ := tame_pair t t'
  obtain ⟨i1, z1⟩ := P.flow mu mv t t' symr1
  obtain ⟨i2, z2⟩ := P.flow mu mv t t' symr2
  have ml : Measurable fun z : Two × Two => lg z.1.2 - lg z.2.2 :=
      (lg_meas.comp measurable_fst.snd).sub (lg_meas.comp measurable_snd.snd)
  obtain ⟨I1, Z1⟩ := vertex_mean mu mv ((symr1 (c := c)).meas.mul ml) i1
  obtain ⟨I2, Z2⟩ := vertex_mean mu mv ((symr2 (c := c)).meas.mul ml) i2
  have ne : ∀ᵐ z ∂π.prod (π.prod π), z.1.1 ≠ z.2.2.1 := by
    have m : MeasurableSet {w : Two × Two | w.1.1 ≠ w.2.1} :=
        (measurableSet_eq_fun measurable_fst.fst measurable_snd.fst).compl
    have a : ∀ᵐ w ∂π.prod π, w.1.1 ≠ w.2.1 := (Measure.ae_prod_iff_ae_ae m).2 (.of_forall fun w => by
      have l : logistic {w.1} = 0 := measure_singleton _
      rw [← e', Measure.map_apply measurable_fst (measurableSet_singleton _)] at l
      exact (measure_eq_zero_iff_ae_notMem.1 l).mono fun v hv h => hv h.symm)
    exact ((MeasurePreserving.id π).prod (measurePreserving_snd (μ := π) (ν := π))).quasiMeasurePreserving.ae a
  have key := integral_mono_ae I2 (I1.add (integrable_const (Real.log 3))) (by
    have a := (Measure.quasiMeasurePreserving_fst (μ := π) (ν := π.prod π)).ae n
    have q := (Measure.quasiMeasurePreserving_fst (μ := π) (ν := π)).ae n
    have q' := (Measure.quasiMeasurePreserving_snd (μ := π) (ν := π)).ae n
    have b := (Measure.quasiMeasurePreserving_snd (μ := π) (ν := π.prod π)).ae (q.and q')
    filter_upwards [a, b, ne] with ⟨a, y, b⟩ ⟨a2, a1⟩ ⟨⟨y2, y1⟩, ⟨b2, b1⟩⟩ hne
    have la : lg a.1 ≠ lg b.1 := fun h => hne ((ENNReal.toReal_eq_toReal_iff' a2.2 b2.2).1
      (Real.log_injOn_pos (ENNReal.toReal_pos a2.1 a2.2) (ENNReal.toReal_pos b2.1 b2.2) h))
    obtain ⟨p, q, C, c1, c2, c3⟩ := is_corner (y := lg y.1) la
    have T := vertex_corner (ENNReal.toReal_pos a1.1 a1.2) (ENNReal.toReal_pos b1.1 b1.2)
        (ENNReal.toReal_pos y1.1 y1.2) C
    have nz {X Y : ℝ≥0∞} (hX : X ≠ 0 ∧ X ≠ ∞) (hY : Y ≠ 0 ∧ Y ≠ ∞) : min X Y⁻¹ ≠ 0 ∧ min X Y⁻¹ ≠ ∞ :=
      ⟨(lt_min (pos_iff_ne_zero.2 hX.1) (ENNReal.inv_pos.2 hY.2)).ne', (min_lt_of_left_lt hX.2.lt_top).ne⟩
    have nm : max a.1 b.1 ≠ 0 ∧ max a.1 b.1 ≠ ∞ :=
      ⟨((pos_iff_ne_zero.2 a2.1).trans_le (le_max_left _ _)).ne', (max_lt a2.2.lt_top b2.2.lt_top).ne⟩
    change r2 (a, both trop cubic false (y, b)) * (lg a.2 - lg (har y.2 b.2)) +
      r2 (b, both trop cubic false (y, a)) * (lg b.2 - lg (har y.2 a.2)) +
      r2 (y, both trop cubic true (a, b)) * (lg y.2 - lg (a.2+b.2)) ≤
      fl a.2 (har y.2 b.2) * (lg a.2 - lg (har y.2 b.2)) + fl b.2
          (har y.2 a.2) * (lg b.2 - lg (har y.2 a.2)) +
      fl y.2 (a.2+b.2) * (lg y.2 - lg (a.2+b.2)) + Real.log 3
    rw [r2_eq a2 (nz y2 b2), r2_eq b2 (nz y2 a2), r2_eq y2 nm]
    change (if 0 < lg a.1 + lg (min y.1 b.1⁻¹) then 1 else 0) * _ +
        (if 0 < lg b.1 + lg (min y.1 a.1⁻¹) then 1 else 0) * _ +
        (if 0 < lg y.1 + lg (max a.1 b.1) then 1 else 0) * _ ≤ _
    rw [lg_min y2 b2, lg_min y2 a2, lg_max a2 b2, c1, c2, c3]
    simp only [fl, lg, har_real y1.1 y1.2 b1.2, har_real y1.1 y1.2 a1.2, ENNReal.toReal_add a1.2 b1.2]
    exact T)
  rw [integral_add' I1 (integrable_const (Real.log 3)), integral_const, probReal_univ, one_smul] at key
  have k1 : ∫ z, r1 z ∂π.prod π = ∫ z, fl z.1 z.2 ∂ν.prod ν := by
    rw [← e, Measure.map_prod_map _ _ measurable_snd measurable_snd,
      integral_map (by fun_prop) fl_meas.aestronglyMeasurable]
    rfl
  have k2 : ∫ z, r2 z ∂π.prod π = 1/2 := by
    have : ∫ z, {z : Two | 1 < z.1*z.2}.indicator (1 : Two → ℝ) z ∂logistic.prod logistic = 1/2 := by
      rw [integral_indicator_one set_meas, measureReal_def, logistic_half,
          ENNReal.toReal_ofReal (by norm_num)]
    rw [← this, ← e', Measure.map_prod_map _ _ measurable_fst measurable_fst,
      integral_map (by fun_prop) (measurable_one.indicator set_meas).aestronglyMeasurable]
    rfl
  have key := Z2.symm.trans_le (key.trans_eq (congrArg (· + Real.log 3) Z1))
  change 3 * ∫ z, r2 z * (lg z.1.2 - lg z.2.2) ∂π.prod (mix2 trop cubic π) ≤
    3 * ∫ z, r1 z * (lg z.1.2 - lg z.2.2) ∂π.prod (mix2 trop cubic π) + Real.log 3 at key
  rw [z1, z2, k1, k2] at key
  linarith

/-- **A lower bound for large x.** -/
theorem G_lower {x : ℝ} (hx : 1 < x) : 2 - 4*Real.log 3/(x-1) ≤ G x := by
  have h := (fix_fixed (by linarith : 0 < x)).flow_ge
  have p : 0 < x - 1 := by linarith
  rw [← le_div_iff₀' p] at h
  unfold G
  linarith [show 4*(Real.log 3/(x-1)) = 4*Real.log 3/(x-1) by ring]

/-- **The profile tends to two.** -/
theorem G_infinity : Tendsto G atTop (𝓝 2) := by
  have l : Tendsto (fun x : ℝ => 2 - 4*Real.log 3/(x-1)) atTop (𝓝 2) := by
    have := (tendsto_atTop_add_const_right atTop (-1:ℝ) tendsto_id).const_div_atTop (4*Real.log 3)
    simpa [sub_eq_add_neg] using this.const_sub 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with x hx using G_lower hx
  · filter_upwards [eventually_gt_atTop 0] with x hx using G_le_two hx

end SparseLaw.Slightly
