module

public import SparseLaw.Slope.Thin

@[expose] public section


/-! # The survival-conditioned recursion and radial observable

The positive numerator has a positive Poisson count. The other count
still has its unconditioned law. Only the radial observable requires two
positive counts.
-/
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival
open PoissonLaw Stationary
local notation "E" => ENNReal.ofReal

variable {d : ℝ≥0} {s q : ℝ} {a z b : RealLaw}

lemma map_right (m : RealLaw) {f : ℝ × ℝ → ℝ} (mf : Measurable f) (e : ∀ x, f (x,0) = 0)
    (h : Split s a b) :
    (m.law.prod a.law).map f =
      E (1-s) • Measure.dirac 0 + E s • (m.law.prod b.law).map f := by
  rw [h.law,Measure.prod_add,Measure.prod_smul_right,Measure.prod_smul_right,
    Measure.map_add _ _ mf,Measure.map_smul _ mf.aemeasurable,Measure.map_smul _ mf.aemeasurable,
    Measure.prod_dirac,Measure.map_map mf (by fun_prop)]
  simp [Function.comp_def,e,Measure.map_const]

/-- The numerator must be positive, leaving the entire opposite law. -/
lemma Split.retain (h : Split s a z) (F : Fixed d q 0 a.law) (i : Split s (mixture d 0 a) b) :
    z.law = ((mixture d 0 a).law.prod b.law).map (message q) := by
  have e : ((mixture d 0 a).law.prod (mixture d 0 a).law).map (message q) = a.law := F.equation
  rw [map_right _ (measurable_message q) (by simp [message]) i] at e
  exact cancel_scale h.pos (cancel_zero (h.law.symm.trans e.symm))

/-- The Bernoulli switch is the mixture of the two displayed output laws. -/
def switched (q s : ℝ) (b : RealLaw) :=
  E (1-s) • b.law.map (fun v => v/q) +
    E s • (b.law.prod b.law).map (message q)

lemma Split.recursion (h : Split s a z) (F : Fixed d q 0 a.law) (i : Split s (mixture d 0 a) b) :
    z.law = switched q s b := by
  rw [h.retain F i,i.law,Measure.add_prod,Measure.prod_smul_left,Measure.prod_smul_left,
    Measure.map_add _ _ (measurable_message q),Measure.map_smul _ (measurable_message q).aemeasurable,
    Measure.map_smul _ (measurable_message q).aemeasurable, Measure.dirac_prod,
    Measure.map_map (measurable_message q) (by fun_prop)]
  simp [switched,Function.comp_def,message]

def mass (q : ℝ) (p : ℝ × ℝ) := p.1*p.2/(q+p.1*p.2)

def radial (q : ℝ) (b : RealLaw) := ∫ p, mass q p ∂b.law.prod b.law

theorem Split.radial (i : Split s a b) (hq : 0 < q) :
    radial q a = s^2 * radial q b := by
  have mf : Measurable (mass q) := by unfold mass; fun_prop
  have I : Integrable (mass q) (b.law.prod b.law) := by
    apply Integrable.of_bound mf.aestronglyMeasurable 1
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae i.active,
      Measure.quasiMeasurePreserving_snd.ae i.active] with z l r
    unfold mass
    rw [Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]
    linarith
  have L : Integrable (fun x => x) ((b.law.prod b.law).map (mass q)) :=
    (integrable_map_measure (by fun_prop) mf.aemeasurable).mpr I
  have J : Integrable (fun x : ℝ => x) (Measure.dirac (0:ℝ)) := integrable_dirac (by simp)
  have j := J.smul_measure (ENNReal.ofReal_ne_top (r := 1-s))
  have l := L.smul_measure (ENNReal.ofReal_ne_top (r := s))
  have e : (a.law.prod b.law).map (mass q) =
      E (1-s) • Measure.dirac 0 + E s • (b.law.prod b.law).map (mass q) := by
    rw [i.law,Measure.add_prod,Measure.prod_smul_left,Measure.prod_smul_left,
      Measure.map_add _ _ mf,Measure.map_smul _ mf.aemeasurable,
      Measure.map_smul _ mf.aemeasurable,Measure.dirac_prod,Measure.map_map mf (by fun_prop)]
    simp [Function.comp_def,mass,Measure.map_const]
  have k := (j.add_measure l).smul_measure (ENNReal.ofReal_ne_top (r := s))
  unfold Survival.radial
  rw [← integral_map (f := fun x => x) mf.aemeasurable (by fun_prop),
    map_right _ mf (by simp [mass]) i, e, integral_add_measure j k, integral_smul_measure,
    integral_smul_measure, integral_add_measure j l, integral_smul_measure, integral_smul_measure,
    integral_map mf.aemeasurable (by fun_prop)]
  simp [ENNReal.toReal_ofReal i.pos.le,sq,mul_assoc]

end SparseLaw.Slope.Survival
