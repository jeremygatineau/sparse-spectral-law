module

public import SparseLaw.Slightly.Unique

@[expose] public section


/-! # Mean flows

Take a fixed law π of pairs, with the law κ before the growth. Let p(I,O) be a symmetric function with
values in [0,1] that depends on the products of the components. An edge has the independent ends O', O with
law κ and the length S, and I = (exp(c S/3) O'₁, exp(c' S/3) O'₂). Then log I₂ - log O₂ = c' S/3 + log O'₂ -
log O₂, and by symmetry the last two terms cancel in the mean:

  E[p(I,O) (log I₂ - log O₂)] = (c'/3) E[S p(I,O)] = (c'/3) E[p(X,X')],

where X and X' are independent with law π (`Pair.flow`). For the last equality put X and X' at the ends of
an edge whose length S + S' is the sum of two exponential variables. Its density is r exp(-r). -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace SparseLaw.Slightly

/-- The sum of two exponential lengths has the density r exp(-r). -/
lemma expo_two {f : ℝ → ℝ≥0∞} (mf : Measurable f) :
    ∫⁻ s, ∫⁻ t, f (s+t) ∂expo ∂expo = ∫⁻ r, ENNReal.ofReal r * f r ∂expo := by
  have E {g : ℝ → ℝ≥0∞} (mg : Measurable g) : ∫⁻ s, g s ∂expo = ∫⁻ s in Ioi 0, ENNReal.ofReal
      (Real.exp (-s)) * g s := by
    rw [expo, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) mg]; rfl
  have a (s : ℝ) : ENNReal.ofReal (Real.exp (-s)) * ∫⁻ t, f (s+t) ∂expo =
      ∫⁻ r, (Iio r).indicator (fun _ => ENNReal.ofReal (Real.exp (-r)) * f r) s := by
    rw [E (by fun_prop), ← lintegral_const_mul _ (by fun_prop), ← lintegral_indicator measurableSet_Ioi,
      ← lintegral_add_left_eq_self (fun r => (Iio r).indicator (fun _ => ENNReal.ofReal (Real.exp (-r)) *
          f r) s) s]
    refine lintegral_congr fun t => ?_
    by_cases h : 0 < t
    · rw [indicator_of_mem (mem_Ioi.2 h), indicator_of_mem (mem_Iio.2 (by linarith)), ← mul_assoc,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add]
    · rw [indicator_of_notMem (mt mem_Ioi.1 h), indicator_of_notMem (mt mem_Iio.1 (by linarith))]
  have mF : Measurable fun s => ∫⁻ t, f (s+t) ∂expo :=
    (by fun_prop : Measurable fun z : ℝ × ℝ => f (z.1+z.2)).lintegral_prod_right'
  have mI : Measurable fun z : ℝ × ℝ => (Iio z.2).indicator
      (fun _ => ENNReal.ofReal (Real.exp (-z.2)) * f z.2) z.1 := by
    have : (fun z : ℝ × ℝ => (Iio z.2).indicator (fun _ => ENNReal.ofReal (Real.exp (-z.2)) * f z.2) z.1) =
        {z : ℝ × ℝ | z.1 < z.2}.indicator fun z => ENNReal.ofReal (Real.exp (-z.2)) * f z.2 := by
      ext z; simp only [indicator, mem_Iio, mem_ofPred_eq]
    rw [this]
    exact (by fun_prop : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (Real.exp (-z.2)) * f z.2).indicator
      (measurableSet_lt measurable_fst measurable_snd)
  rw [E mF, E (by fun_prop)]
  simp only [a]
  rw [lintegral_lintegral_swap mI.aemeasurable, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun r => ?_
  rw [lintegral_indicator_const measurableSet_Iio, Measure.restrict_apply measurableSet_Iio]
  by_cases h : 0 < r
  · rw [indicator_of_mem (mem_Ioi.2 h), show Iio r ∩ Ioi 0 = Ioo 0 r by ext; simp [and_comm],
      Real.volume_Ioo, sub_zero]; ring
  · rw [indicator_of_notMem (mt mem_Ioi.1 h), show Iio r ∩ Ioi 0 = ∅ by
      ext t; simp only [mem_inter_iff, mem_Iio, mem_Ioi, mem_empty_iff_false, iff_false]; intro h'; linarith
          [h'.1, h'.2]]
    simp

/-- Symmetric flows that depend on the products of the components. -/
structure Sym (c c' : ℝ) (p : Two × Two → ℝ) : Prop where
  meas : Measurable p
  nonneg : ∀ z, 0 ≤ p z
  le_one : ∀ z, p z ≤ 1
  move : ∀ s I O, p (lift2 c c' (s, I), O) = p (I, lift2 c c' (s, O))
  swap : ∀ I O, p (I, O) = p (O, I)

variable {c c' : ℝ} {u v : Bool → Two → ℝ≥0∞} {π : Measure Two} {p : Two × Two → ℝ}

lemma grow_add {s t : ℝ} : grow c s * grow c t = grow c (t+s) := by
  rw [grow, grow, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, grow]; ring_nf

/-- Two growths along one edge. -/
private lemma lift2_add {s t : ℝ} {O : Two} : lift2 c c' (t, lift2 c c' (s, O)) = lift2 c c' (s+t, O) := by
  simp only [lift2, ← mul_assoc, grow_add]

/-- The flow between two independent samples of π. -/
private lemma Pair.palm (h : Pair c c' u v π) (mu : ∀ b, Measurable (u b)) (mv : ∀ b, Measurable (v b))
    {P : Two × Two → ℝ≥0∞}
    (mP : Measurable P) (move : ∀ s I O, P (lift2 c c' (s, I), O) = P (I, lift2 c c' (s, O))) :
    ∫⁻ z, P z ∂π.prod π = ∫⁻ w, ENNReal.ofReal w.1 * P (lift2 c c' (w.1, w.2.1), w.2.2)
      ∂expo.prod ((mix2 u v π).prod (mix2 u v π)) := by
  have := h.prob
  have := mix2_prob (π := π) mu mv
  have eq := h.eq
  generalize mix2 u v π = κ at *
  have mL : Measurable (lift2 c c') := lift2_meas
  have pull {g : Two → ℝ≥0∞} (mg : Measurable g) : ∫⁻ z, g z ∂π = ∫⁻ s, ∫⁻ O, g
      (lift2 c c' (s, O)) ∂κ ∂expo := by
    conv_lhs => rw [← eq]
    rw [lintegral_map mg mL, lintegral_prod (fun z => g (lift2 c c' z)) (mg.comp mL).aemeasurable]
  have e (s t : ℝ) (O O' : Two) : P (lift2 c c' (s, O), lift2 c c' (t, O')) = P (lift2 c c' (s+t, O), O') := by
    rw [← move, lift2_add]
  generalize lift2 c c' = L at *
  let f : ℝ → ℝ≥0∞ := fun r => ∫⁻ z, P (L (r, z.1), z.2) ∂κ.prod κ
  have m3 : Measurable fun w : ℝ × (Two × Two) => P (L (w.1, w.2.1), w.2.2) :=
    mP.comp ((mL.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd)
  have m2 (r : ℝ) : Measurable fun z : Two × Two => P (L (r, z.1), z.2) := m3.comp measurable_prodMk_left
  have mf : Measurable f := m3.lintegral_prod_right'
  rw [lintegral_prod _ mP.aemeasurable, pull (mP.lintegral_prod_right')]
  have inner (s : ℝ) : ∫⁻ O, ∫⁻ b, P (L (s, O), b) ∂π ∂κ = ∫⁻ t, f (s+t) ∂expo := by
    have m5 : Measurable fun w : (Two × ℝ) × Two => P (L (s+w.1.2, w.1.1), w.2) :=
      mP.comp ((mL.comp ((measurable_fst.snd.const_add s).prodMk measurable_fst.fst)).prodMk measurable_snd)
    have m4 : Measurable fun w : Two × ℝ => ∫⁻ O', P (L (s+w.2, w.1), O') ∂κ := m5.lintegral_prod_right'
    have k (O : Two) : ∫⁻ b, P (L (s, O), b) ∂π = ∫⁻ t, ∫⁻ O', P (L (s+t, O), O') ∂κ ∂expo := by
      rw [pull (g := fun b => P (L (s, O), b)) (mP.comp measurable_prodMk_left)]; simp only [e]
    simp only [k]
    rw [lintegral_lintegral_swap m4.aemeasurable]
    exact lintegral_congr fun t => (lintegral_prod (fun z : Two × Two => P (L (s+t, z.1),
        z.2)) (m2 _).aemeasurable).symm
  simp only [inner]
  rw [expo_two mf, lintegral_prod (fun w : ℝ × (Two × Two) => ENNReal.ofReal w.1 * P (L (w.1, w.2.1), w.2.2))
    (measurable_fst.ennreal_ofReal.mul m3).aemeasurable]
  exact lintegral_congr fun r => (lintegral_const_mul _ (m2 r)).symm

/-- The logarithmic difference and the length-weighted test have the same
mean after multiplication of the latter by the growth rate divided by three.
Size biasing eliminates the length. -/
structure MeanFlow (c c' a : ℝ) (r : Two → ℝ≥0∞) (π κ : Measure Two)
    (p : Two × Two → ℝ) : Prop where
  log_int : Integrable (fun z => p z * (lg (r z.1) - lg (r z.2))) (π.prod κ)
  length_int : Integrable (fun w => p (lift2 c c' (w.1,w.2.1),w.2.2)*w.1) (expo.prod (κ.prod κ))
  test_int : Integrable p (π.prod π)
  log_mean : (∫ z, p z * (lg (r z.1) - lg (r z.2)) ∂π.prod κ) =
    a/3 * ∫ w, p (lift2 c c' (w.1,w.2.1),w.2.2)*w.1 ∂expo.prod (κ.prod κ)
  length_mean : (∫ w, p (lift2 c c' (w.1,w.2.1),w.2.2)*w.1 ∂expo.prod (κ.prod κ)) =
    ∫ z, p z ∂π.prod π

theorem Pair.flow_at (h : Pair c c' u v π) (mu : ∀ b, Measurable (u b)) (mv : ∀ b, Measurable (v b))
    {a : ℝ} {r : Two → ℝ≥0∞} (mr : Measurable r)
    (grow_r : ∀ s I, r (lift2 c c' (s,I)) = grow a s * r I)
    (t : Tame (π.map r)) (k : Tame ((mix2 u v π).map r)) (S : Sym c c' p) :
    MeanFlow c c' a r π (mix2 u v π) p := by
  have := h.prob
  have := mix2_prob (π := π) mu mv
  have E := h.edge mu mv
  have palm := h.palm mu mv S.meas.ennreal_ofReal fun s I O => by rw [S.move]
  have i2 := (integrable_map_measure lg_meas.aestronglyMeasurable mr.aemeasurable).mp t.int
  have j2 := (integrable_map_measure lg_meas.aestronglyMeasurable mr.aemeasurable).mp k.int
  have n := ae_of_ae_map mr.aemeasurable k.ne
  set κ := mix2 u v π
  have mg : Measurable fun z : Two × Two => p z * (lg (r z.1) - lg (r z.2)) :=
    S.meas.mul ((lg_meas.comp (mr.comp measurable_fst)).sub (lg_meas.comp (mr.comp measurable_snd)))
  have bd {α : Type} [MeasurableSpace α] {m : Measure α} {q g : α → ℝ} (mq : Measurable q) (q0 : ∀ z,
      0 ≤ q z) (q1 : ∀ z, q z ≤ 1)
      (i : Integrable g m) : Integrable (fun z => q z * g z) m :=
    i.bdd_mul mq.aestronglyMeasurable (c := 1)
        (.of_forall fun z => by rw [Real.norm_of_nonneg (q0 z)]; exact q1 z)
  have i : Integrable (fun z : Two × Two => p z * (lg (r z.1) - lg (r z.2))) (π.prod κ) :=
    bd S.meas S.nonneg S.le_one ((i2.comp_fst κ).sub (j2.comp_snd π))
  -- the flow on an edge
  let q : ℝ × (Two × Two) → ℝ := fun w => p (lift2 c c' (w.1, w.2.1), w.2.2)
  have mq : Measurable q := S.meas.comp E.measurable
  have q0 w : 0 ≤ q w := S.nonneg _
  have q1 w : q w ≤ 1 := S.le_one _
  have is : Integrable (fun w : ℝ × (Two × Two) => w.1) (expo.prod (κ.prod κ)) := by
    have := (expo_pow 1).1
    simp only [pow_one] at this
    exact this.comp_fst _
  have ia : Integrable (fun w : ℝ × (Two × Two) => lg (r w.2.1)) (expo.prod (κ.prod κ)) :=
      (j2.comp_fst κ).comp_snd expo
  have ib : Integrable (fun w : ℝ × (Two × Two) => lg (r w.2.2)) (expo.prod (κ.prod κ)) :=
      (j2.comp_snd κ).comp_snd expo
  have e1 : ∫ z, p z * (lg (r z.1) - lg (r z.2)) ∂π.prod κ = ∫ w,
      (a/3*(q w * w.1) + (q w * lg (r w.2.1) - q w * lg (r w.2.2)))
      ∂expo.prod (κ.prod κ) := by
    rw [← E.map_eq, integral_map E.measurable.aemeasurable mg.aestronglyMeasurable]
    have a : ∀ᵐ w ∂expo.prod (κ.prod κ), r w.2.1 ≠ 0 ∧ r w.2.1 ≠ ∞ :=
      (Measure.quasiMeasurePreserving_snd (μ := expo) (ν := κ.prod κ)).ae
        ((Measure.quasiMeasurePreserving_fst (μ := κ) (ν := κ)).ae n)
    refine integral_congr_ae (a.mono fun w hw => ?_)
    change p (lift2 c c' (w.1, w.2.1), w.2.2) * (lg (r (lift2 c c' (w.1,w.2.1))) - lg (r w.2.2)) = _
    rw [grow_r,lg_grow hw.1 hw.2]
    simp only [q]; ring
  have sw : ∫ w, q w * lg (r w.2.2) ∂expo.prod (κ.prod κ) = ∫ w, q w * lg (r w.2.1) ∂expo.prod (κ.prod κ) := by
    have s := edge_swap (κ := κ) (f := fun w => q w * lg (r w.2.1))
        (mq.mul (lg_meas.comp (mr.comp measurable_snd.fst)))
    rw [← s]
    refine integral_congr_ae (.of_forall fun w => ?_)
    change p _ * _ = p _ * _
    rw [S.swap, ← S.move]
  have e2 : ∫ z, p z ∂π.prod π = ∫ w, q w * w.1 ∂expo.prod (κ.prod κ) := by
    have pos : 0 ≤ᵐ[expo.prod (κ.prod κ)] fun w => q w * w.1 :=
      ((Measure.quasiMeasurePreserving_fst (μ := expo) (ν := κ.prod κ)).ae expo_pos).mono fun w hw =>
          mul_nonneg (q0 w) (le_of_lt hw)
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall S.nonneg) S.meas.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae pos (mq.mul measurable_fst).aestronglyMeasurable, palm]
    congr 1
    refine lintegral_congr fun w => ?_
    rw [mul_comm, ← ENNReal.ofReal_mul (S.nonneg _)]
  have l1 := bd mq q0 q1 is
  have l2 := bd mq q0 q1 ia
  have l3 := bd mq q0 q1 ib
  have l4 : Integrable (fun w => q w * lg (r w.2.1) - q w * lg (r w.2.2)) (expo.prod (κ.prod κ)) := l2.sub l3
  have ip : Integrable p (π.prod π) :=
    .of_bound S.meas.aestronglyMeasurable 1 (.of_forall fun z => by
      rw [Real.norm_of_nonneg (S.nonneg z)]; exact S.le_one z)
  refine ⟨i,l1,ip,?_,e2.symm⟩
  rw [e1, integral_add (l1.const_mul _) l4, integral_const_mul, integral_sub l2 l3, sw, sub_self, add_zero]

/-- **The mean flow.** -/
theorem Pair.flow (h : Pair c c' u v π) (mu : ∀ b, Measurable (u b)) (mv : ∀ b, Measurable (v b))
    (t : Tame (π.map Prod.fst))
    (t' : Tame (π.map Prod.snd)) (S : Sym c c' p) :
    Integrable (fun z => p z * (lg z.1.2 - lg z.2.2)) (π.prod (mix2 u v π)) ∧
      ∫ z, p z * (lg z.1.2 - lg z.2.2) ∂π.prod (mix2 u v π) = c'/3 * ∫ z, p z ∂π.prod π := by
  have V := h.flow_at mu mv (a := c') measurable_snd (fun _ _ => rfl) t'
    (h.tame mu mv t t').2 S
  exact ⟨V.log_int,V.log_mean.trans (congrArg (c'/3 * ·) V.length_mean)⟩

end SparseLaw.Slightly
