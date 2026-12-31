module

public import SparseLaw.Slope.LogPrimitive

@[expose] public section


/-! # Conditioning both sides of the pair insertion identity

The two inserted children have total mass two. Restoring the common
zero atom multiplies the live difference by s. The same s occurs on
the output side for two stationary laws at the given price.
-/
open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert.Segment
open PoissonLaw Survival Stationary

variable {b : Base} {s p q : ℝ} {a c y z : RealLaw} {K : ℝ}

lemma split_test (h : Split s a z) {F : ℝ → ℝ} (m : Measurable F) (l : ∀ x, |F x| ≤ K) :
    (∫ x, F x ∂a.law) = (1-s)*F 0 + s*∫ x, F x ∂z.law := by
  have i (P : Measure ℝ) [IsFiniteMeasure P] : Integrable F P :=
    .of_bound m.aestronglyMeasurable K (.of_forall l)
  rw [h.law,integral_add_measure ((i _).smul_measure ENNReal.ofReal_ne_top)
    ((i _).smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.mpr h.le),ENNReal.toReal_ofReal h.pos.le,
    integral_dirac,smul_eq_mul,smul_eq_mul]

def live (m : RealLaw) (F : ℝ → ℝ) := ∫ x, F (log x) ∂m.law

lemma delta (P : Probe b) (F : ℝ → ℝ) (m : Measurable F) (l : ∀ x, |F x| ≤ K) (t : ℝ) :
    (∫ v, P.diff F t v ∂P.pair) =
      P.d * (inserted P.d P.q P.pair (F ∘ log) (exp t) -
        inserted P.d P.q P.pair (F ∘ log) 1) := by
  have h (u : ℝ) : Integrable (fun v => F (P.x (exp u) v) + F (P.y (exp u) v)) P.pair :=
    .of_bound ((m.comp (P.mx _)).add (m.comp (P.my _))).aestronglyMeasurable (K+K)
      (.of_forall fun _ => (norm_add_le _ _).trans (add_le_add (l _) (l _)))
  have e : (∫ v, P.diff F t v ∂P.pair) =
      P.d * ((∫ v, F (P.x (exp t) v) + F (P.y (exp t) v) ∂P.pair) -
          (∫ v, F (P.x (exp 0) v) + F (P.y (exp 0) v) ∂P.pair)) := by
    rw [← integral_sub (h _) (h _),← integral_const_mul]
    refine integral_congr_ae (.of_forall fun v => ?_)
    unfold Probe.diff
    ring
  rw [exp_zero] at e
  exact e

def response (P : Probe b) (F : ℝ → ℝ) (t : ℝ) := ∫ v, P.diff F t v ∂P.pair

lemma centered (P : Probe b) (F : ℝ → ℝ) (m : Measurable F) (l : ∀ x, |F x| ≤ K)
    (h : Split s a z) :
    live z (response P F) =
      P.d*((∫ x, inserted P.d P.q P.pair (F ∘ log) x ∂z.law) -
        inserted P.d P.q P.pair (F ∘ log) 1) := by
  have i : Integrable (inserted P.d P.q P.pair (F ∘ log)) z.law :=
    .of_bound (inserted_meas _ _ (m.comp measurable_log) _).aestronglyMeasurable (K+K)
      (.of_forall (inserted_bound _ _ (fun x => l (log x)) _))
  unfold live response
  simp_rw [delta P F m l]
  rw [integral_const_mul]
  congr 1
  have e : (fun x => inserted P.d P.q P.pair (F ∘ log) (exp (log x))) =ᵐ[z.law]
      inserted P.d P.q P.pair (F ∘ log) := h.active.mono fun x hx => by dsimp only; rw [exp_log hx]
  rw [integral_sub (i.congr e.symm) (integrable_const _),integral_congr_ae e,
    integral_const,probReal_univ,one_smul]

def atSegment (b : Base) (hp : 0 < p) (A : Fixed b.d q 0 a.law) (C : Fixed b.d p 0 c.law) :=
  b.avg A.nonneg C.nonneg p hp (volume : Measure UnitSeg)

def price (d : ℝ≥0) (a : RealLaw) (q p : ℝ) (F : ℝ → ℝ) :=
  ∫ v, F (log (message p v)) - F (log (message q v)) ∂inputPair d 0 a

theorem bounded (hp : 0 < p) (A : Fixed b.d q 0 a.law) (C : Fixed b.d p 0 c.law)
    (H : Split s a y) (J : Split s c z) {F : ℝ → ℝ} (m : Measurable F) (l : ∀ x, |F x| ≤ K) :
    s*(live z F - live y F) = s*(live z (response (atSegment b hp A C) F) -
      live y (response (atSegment b hp A C) F)) + price b.d a q p F := by
  let g := F ∘ log
  have mg : Measurable g := m.comp measurable_log
  have lg : ∀ x, |g x| ≤ K := fun x => l _
  have w := change b.d p a c mg lg
  have A' : output b.d q a = a.law := A.equation
  have C' : output b.d p c = c.law := C.equation
  have cost : price b.d a q p F = (∫ x, g x ∂output b.d p a) - ∫ x, g x ∂output b.d q a := by
    have i (r : ℝ) : Integrable (fun v => g (message r v)) (inputPair b.d 0 a) :=
      .of_bound (mg.comp (measurable_message r)).aestronglyMeasurable K (.of_forall fun _ => lg _)
    rw [output,output,integral_map (measurable_message _).aemeasurable mg.aestronglyMeasurable,
      integral_map (measurable_message _).aemeasurable mg.aestronglyMeasurable,← integral_sub (i _) (i _)]
    rfl
  rw [A',split_test H mg lg] at cost
  rw [C',split_test J mg lg,
    split_test J (inserted_meas _ _ mg _) (inserted_bound _ _ lg _),
    split_test H (inserted_meas _ _ mg _) (inserted_bound _ _ lg _)] at w
  rw [centered _ _ m l J,centered _ _ m l H,cost]
  change s*((∫ x, g x ∂z.law) - (∫ x, g x ∂y.law)) =
    s*(b.d*((∫ x, inserted b.d p (R b.d a c) g x ∂z.law) - inserted b.d p (R b.d a c) g 1) -
    b.d*((∫ x, inserted b.d p (R b.d a c) g x ∂y.law) - inserted b.d p (R b.d a c) g 1)) + _
  linear_combination w

end SparseLaw.Slope.LogInsert.Segment
