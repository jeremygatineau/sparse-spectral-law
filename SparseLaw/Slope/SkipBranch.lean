module

public import SparseLaw.Slope.ConditionalLaw

@[expose] public section


/-! # The first branch after the pure dilation

Split the positive-count measure at one. A single child is skipped only
when the other list is empty. No subtraction of measures is needed.
-/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival
open PoissonLaw Stationary Slightly
local notation "E" => ENNReal.ofReal

variable {d : ℝ≥0} {s q : ℝ} {a z b : RealLaw}

lemma block_one (r d : ℝ≥0) (z : RealLaw) :
    block r d 0 z 1 = E (Real.exp (-r)*(r:ℝ)) • z.law.map (fun v : ℝ => v / d) := by
  have e : inputSum d 0 1 = (fun v : ℝ => v / d) ∘ (fun w : ℕ → ℝ => w 0) := by
    ext; simp [inputSum,PoissonMoments.input]
  rw [block,e,← Measure.map_map (by fun_prop) (measurable_pi_apply (X := fun _ : ℕ => ℝ) 0),iidLaw,infinitePi_eval]
  simp [poissonMeasure_singleton_eq,poissonWeight]

/-- Unnormalized law for the disjoint cases L=0, K≥2 and L≥1, K≥1.
Here b is the law of one positive input sum. -/
def branch (d : ℝ≥0) (q s : ℝ) (z b : RealLaw) : Measure ℝ :=
  E (1-s) • (tail (d*s.toNNReal) d z 2).map (fun v => v/q) +
    E s • (b.law.prod (tail (d*s.toNNReal) d z 1)).map (message q)

def dilate (d : ℝ≥0) (q x : ℝ) := x/((d:ℝ)*q)

lemma detach {w : RealLaw} (h : Split s a z) (eq : s = 1 - Real.exp (-(d*s)))
    (hw : w.law = ((mixture d 0 a).law.prod b.law).map (message q))
    (i : Split s (mixture d 0 a) b) (e : tail (d*s.toNNReal) d z 1 = E s • b.law) :
    E s • w.law = branch d q s z b +
      (E s * E (skipProb d s)) • z.law.map (dilate d q) := by
  let r := d*s.toNNReal
  have l : E s • w.law = ((mixture d 0 a).law.prod (tail r d z 1)).map (message q) := by
    rw [hw,show tail r d z 1 = _ from e,Measure.prod_smul_right,
      Measure.map_smul _ (measurable_message q).aemeasurable]
  have fin : IsFiniteMeasure (tail r d z 1) := by
    constructor
    rw [show tail r d z 1 = _ from e,smul_apply,smul_eq_mul,measure_univ,mul_one]
    exact ENNReal.ofReal_lt_top
  have first : ((Measure.dirac (0:ℝ)).prod (tail r d z 1)).map (message q) =
      (tail r d z 1).map (fun v => v/q) := by
    rw [Measure.dirac_prod,Measure.map_map (measurable_message q) (by fun_prop)]
    simp [message,Function.comp_def]
  have p : E (1-s) * E (Real.exp (-r)*(r:ℝ)) = E s * E (skipProb d s) := by
    rw [← ENNReal.ofReal_mul (sub_nonneg.mpr h.le),← ENNReal.ofReal_mul h.pos.le]
    have re : (r:ℝ) = d*s := by simp [r,Real.coe_toNNReal _ h.pos.le]
    rw [re,show Real.exp (-(d*s)) = 1-s by linarith]
    unfold skipProb
    congr 1
    ring
  rw [l,i.law,Measure.add_prod,Measure.prod_smul_left,Measure.prod_smul_left,
    Measure.map_add _ _ (measurable_message q), Measure.map_smul _ (measurable_message q).aemeasurable,
    Measure.map_smul _ (measurable_message q).aemeasurable,first]
  have sub : E (1-s) • (tail r d z 1).map (fun v => v/q) =
      (E s * E (skipProb d s)) • z.law.map (dilate d q) +
        E (1-s) • (tail r d z 2).map (fun v => v/q) := by
    rw [tail_succ r d z 1,block_one,Measure.map_add _ _ (by fun_prop),
      Measure.map_smul _ (by fun_prop),Measure.map_map (by fun_prop) (by fun_prop),
      smul_add,smul_smul,p]
    simp only [Function.comp_def, show (fun x : ℝ => x/d/q) = dilate d q by ext; unfold dilate; field_simp]
  rw [sub,add_assoc,add_comm]
  rfl

lemma unroll (h : Split s a z) (F : Fixed d q 0 a.law) (hd : 0 < (d:ℝ)) (hq : 0 < q)
    (i : Split s (mixture d 0 a) b) (e : tail (d*s.toNNReal) d z 1 = E s • b.law) :
    E s • z.law = branch d q s z b +
      (E s * E (skipProb d s)) • z.law.map (dilate d q) :=
  detach h (h.survival F hd hq) (h.retain F i) i e

/-- The next branching vertex has its own probability law. -/
theorem normalize_detached {w : RealLaw} (h : Split s a z) (hd : 1 < (d:ℝ))
    (eq : s = 1 - Real.exp (-(d*s)))
    (hw : w.law = ((mixture d 0 a).law.prod b.law).map (message q))
    (i : Split s (mixture d 0 a) b) (e : tail (d*s.toNNReal) d z 1 = E s • b.law) :
    ∃ o : RealLaw, branch d q s z b = E (s*(1-skipProb d s)) • o.law ∧
      w.law = E (1-skipProb d s) • o.law + E (skipProb d s) • z.law.map (dilate d q) := by
  have l := detach h eq hw i e
  have hs := h.pos
  have h0 : 0 ≤ skipProb d s := by unfold skipProb; positivity
  have h1 := (extinction_margin hd hs eq).2.1
  have a0 := sub_pos.mpr h1
  have mass : branch d q s z b univ = E (s*(1-skipProb d s)) := by
    have j := congrArg (fun μ : Measure ℝ => μ univ) l
    simp only [smul_apply,add_apply,smul_eq_mul,Measure.map_apply (show Measurable
      (dilate d q) by unfold dilate; fun_prop) MeasurableSet.univ,preimage_univ,measure_univ,mul_one] at j
    apply (ENNReal.add_left_inj (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := s))
      (ENNReal.ofReal_ne_top (r := skipProb d s)))).mp
    rw [← j, ← ENNReal.ofReal_mul hs.le,← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  obtain ⟨o,ho⟩ := normalize (mul_pos hs a0) mass
  refine ⟨o,ho,cancel_scale hs ?_⟩
  rw [l,ho,smul_add,smul_smul,smul_smul,ENNReal.ofReal_mul hs.le]

theorem first_branch (h : Split s a z) (F : Fixed d q 0 a.law) (hd : 1 < (d:ℝ)) (hq : 0 < q)
    (i : Split s (mixture d 0 a) b) (e : tail (d*s.toNNReal) d z 1 = E s • b.law) :
    ∃ o : RealLaw, branch d q s z b = E (s*(1-skipProb d s)) • o.law ∧
      z.law = E (1-skipProb d s) • o.law + E (skipProb d s) • z.law.map (dilate d q) :=
  normalize_detached h hd (h.survival F (zero_lt_one.trans hd) hq) (h.retain F i) i e

end SparseLaw.Slope.Survival
