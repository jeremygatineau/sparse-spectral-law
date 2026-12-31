module

public import SparseLaw.Tree.TwoType

@[expose] public section


/-! Existence of the stationary law for η > 0.

`limits` gives two extremal solutions x₋ ≤ x₊ of the crossed equations on the tree. Their means agree.
Indeed, let a and b be the laws of the U- and the V-children, so that U V/(q + U V) = U X with X of
law c. The Poisson size-bias identity `mecke` in the U-children gives (`balance`)

  E[U X] = η E c + ∬ y x / (1 + y x / d) da(y) dc(x).

Exchanging the roles of the two laws changes neither E[U V/(q + U V)] nor the double integral, hence
η E x₋ = η E x₊ (`means_eq`). Ordered functions with equal means agree almost surely, so the two
crossed equations are one, and `common_limit` gives a fixed point that is a function of the tree. -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Stationary
open PoissonLaw

variable {d : ℝ≥0} {q η : ℝ} {a b c : RealLaw}
local notation "E" => ENNReal.ofReal

private lemma mixture_ge_shift (ha : ∀ᵐ y ∂a.law, 0 ≤ y) : ∀ᵐ u ∂(mixture d η a).law, η ≤ u :=
  PoissonMoments.mixture_ge d η (fun i => measurable_pi_apply i) fun i =>
    ae_of_ae_map (measurable_pi_apply i).aemeasurable (p := fun y => 0 ≤ y)
      (by rw [iidLaw, infinitePi_eval]; exact ha)

/-- E[U X], the quantity which is symmetric in the two inputs. -/
def crossTerm (q : ℝ) (z : ℝ × ℝ) := E (z.1 * message q z)

/-- The size-bias correction, symmetric in the two laws. -/
def correction (d : ℝ≥0) (a c : RealLaw) :=
  ∫⁻ z : ℝ × ℝ, E (z.1 * z.2 / (1 + z.1 * z.2 / d)) ∂a.law.prod c.law

/-- E[U X] = η E X + correction, when U has children of law a and X has law c. -/
lemma balance (hd : 0 < (d : ℝ)) (he : 0 < η) (hq : 0 < q)
    (ha : ∀ᵐ y ∂a.law, 0 ≤ y) (hb : ∀ᵐ v ∂b.law, η ≤ v)
    (hc : ((mixture d η a).law.prod b.law).map (message q) = c.law) :
    (∫⁻ z, crossTerm q z ∂(mixture d η a).law.prod b.law) =
      E η * (∫⁻ x, E x ∂c.law) + correction d a c := by
  let P := (mixture d η a).law
  let f := fun z : ℝ × ℝ => E (z.1 - η) * E (message q z)
  let g := fun z : (ℝ × ℝ) × ℝ => E (z.2 * message q z.1 / (1 + z.2 * message q z.1 / d))
  have mm := (measurable_message q).ennreal_ofReal
  have mf : Measurable f := by unfold f message; fun_prop
  have mg : Measurable g := by unfold g message; fun_prop
  have split : (∫⁻ z, crossTerm q z ∂P.prod b.law) =
      ∫⁻ z, E η * E (message q z) + f z ∂P.prod b.law := by
    apply lintegral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (mixture_ge_shift (d := d) (η := η) ha),
      Measure.quasiMeasurePreserving_snd.ae hb] with z hu hv
    have u := he.trans_le hu
    have v := he.trans_le hv
    have p : 0 ≤ message q z := by unfold message; positivity
    unfold crossTerm f
    rw [ENNReal.ofReal_mul u.le, ← add_mul, ← ENNReal.ofReal_add he.le (sub_nonneg.mpr hu),
      add_sub_cancel]
  rw [split, lintegral_add_left (mm.const_mul _), lintegral_const_mul _ mm, ← hc,
    lintegral_map ENNReal.measurable_ofReal (measurable_message q)]
  congr 1
  have eq : correction d a c = ∫⁻ z, g z ∂(P.prod b.law).prod a.law := by
    unfold correction
    rw [lintegral_prod _ (by fun_prop), lintegral_prod_symm g mg.aemeasurable]
    refine lintegral_congr fun y => ?_
    rw [← hc, lintegral_map (by fun_prop) (measurable_message q)]
  rw [eq, lintegral_prod g mg.aemeasurable, lintegral_prod_symm f mf.aemeasurable,
    lintegral_prod_symm _ mg.lintegral_prod_right'.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hb] with v hv
  refine (mecke d η a hd ha (F := fun u => E (message q (u, v))) (by unfold message; fun_prop)).trans ?_
  apply lintegral_congr_ae
  filter_upwards [mixture_ge_shift (d := d) (η := η) ha] with u hu
  apply lintegral_congr_ae
  filter_upwards [ha] with y hy
  have up := he.trans_le hu
  have vp := he.trans_le hv
  unfold g message
  rw [← ENNReal.ofReal_mul hy]
  congr 1
  field_simp
  ring

/-- Two nonnegative laws which solve the crossed equations have the same mean. -/
private lemma means_eq (hd : 0 < (d : ℝ)) (he : 0 < η) (hq : 0 < q)
    (ha : ∀ᵐ y ∂a.law, 0 ≤ y) (hb : ∀ᵐ y ∂b.law, 0 ≤ y)
    (ab : ((mixture d η a).law.prod (mixture d η b).law).map (message q) = b.law)
    (ba : ((mixture d η b).law.prod (mixture d η a).law).map (message q) = a.law) :
    (∫⁻ x, E x ∂b.law) = ∫⁻ x, E x ∂a.law := by
  let P := (mixture d η a).law.prod (mixture d η b).law
  have symm : correction d b a = correction d a b := by
    unfold correction
    rw [← Measure.prod_swap (μ := a.law) (ν := b.law), lintegral_map (by fun_prop) measurable_swap]
    simp only [Prod.fst_swap, Prod.snd_swap, mul_comm]
  have e := balance hd he hq ha (mixture_ge_shift hb) ab
  have f := balance hd he hq hb (mixture_ge_shift ha) ba
  have mc : Measurable (crossTerm q) := by unfold crossTerm message; fun_prop
  have sw (z : ℝ × ℝ) : crossTerm q z.swap = crossTerm q z := by
    simp only [crossTerm, message, Prod.fst_swap, Prod.snd_swap, ← mul_div_assoc, mul_comm]
  rw [symm, ← Measure.prod_swap (μ := (mixture d η a).law) (ν := (mixture d η b).law),
    lintegral_map mc measurable_swap] at f
  simp only [sw] at f
  have bound : (∫⁻ z, crossTerm q z ∂P) ≤ ∫⁻ _z, 1 ∂P := by
    apply lintegral_mono_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (mixture_ge_shift (d := d) (η := η) ha),
      Measure.quasiMeasurePreserving_snd.ae (mixture_ge_shift (d := d) (η := η) hb)] with z hu hv
    have u := he.trans_le hu
    have v := he.trans_le hv
    change E (z.1 * (z.2 / (q + z.1 * z.2))) ≤ 1
    rw [← mul_div_assoc, ENNReal.ofReal_le_one]
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left hq.le)
  have fin : correction d a b ≠ ⊤ := ne_of_lt ((le_add_self.trans e.ge).trans_lt
    (bound.trans_lt (by simp [P])))
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr he).ne' ENNReal.ofReal_ne_top).mp
    ((ENNReal.add_left_inj fin).mp (e.symm.trans f))

/-- On the Poisson tree both extremal iterates converge almost surely to the same function x of the
environment. It solves the stationary equation pathwise, and its law is a fixed point. -/
theorem Tree.common_limit (hd : 0 < (d:ℝ)) (hq : 0 < q) (he : 0 < η) :
    ∃ x : Tree.Env → ℝ, Measurable x ∧ Fixed d q η ((Tree.poisson d).map x) ∧
      x =ᵐ[Tree.poisson d] Tree.step Tree.offspring d q η x x ∧
      ∀ᵐ w ∂Tree.poisson d, ∀ s, Tendsto
        (fun n => Tree.iter Tree.offspring d q η n s w) atTop (𝓝 (x w)) := by
  let μ := Tree.poisson d
  obtain ⟨x, le, H⟩ := Tree.limits (T := Tree.offspring) hd hq he
  have mx (s) : Measurable (x s) := measurable_of_tendsto_metrizable
    (Tree.measurable_iter d η q · s) (tendsto_pi_nhds.mpr (H s).1)
  let p : Bool → RealLaw := fun s => ⟨μ.map (x s), inferInstance⟩
  have pos (s) : ∀ᵐ y ∂(p s).law, 0 ≤ y :=
    (ae_map_iff (mx s).aemeasurable measurableSet_Ici).2 (.of_forall (H s).2.1)
  have crossed (s) : ((mixture d η (p !s)).law.prod (mixture d η (p s)).law).map (message q) =
      (p s).law := by
    rw [← Tree.map_step η q (mx s) (mx !s)]
    exact congrArg (Measure.map · μ) (H s).2.2.2.symm
  have eq := means_eq hd he hq (pos true) (pos false) (crossed false) (crossed true)
  have ix (s) : Integrable (x s) μ := (integrable_const (1/η)).mono' (mx s).aestronglyMeasurable
    (.of_forall fun w => by rw [Real.norm_of_nonneg ((H s).2.1 w)]; exact (H s).2.2.1 w)
  have ev (s) : (∫ w, x s w ∂μ) = (∫⁻ y, E y ∂(p s).law).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall (H s).2.1) (mx s).aestronglyMeasurable,
      lintegral_map ENNReal.measurable_ofReal (mx s)]
  have same : x false =ᵐ[μ] x true := (integral_eq_iff_of_ae_le (ix false) (ix true)
    (.of_forall le)).mp (by rw [ev, ev, eq])
  have pe : p true = p false := by simp only [p, Measure.map_congr same]
  refine ⟨x false, mx false, ⟨(p false).prob, pos false, ?_⟩, ?_, ?_⟩
  · have := crossed false
    rwa [Bool.not_false, pe] at this
  · filter_upwards [Tree.children_ae same] with w ch
    refine (congrFun (H false).2.2.2 w).trans ?_
    simp only [Tree.step, Tree.branchInput, LogRatio.Tree.avg, Bool.not_false, fun i => ch false i]
  · filter_upwards [same] with w hw
    rintro (_ | _)
    · exact (H false).1 w
    · rw [hw]; exact (H true).1 w

end SparseLaw.Stationary
