module

public import SparseLaw.Slope.SkippedOperator

@[expose] public section


/-! # Sum the two copies of each residual triple -/
open MeasureTheory Set Filter Topology Real
noncomputable section
namespace SparseLaw.Slope.LogInsert.Skipped
variable (P : Skipped)

def eval (n : ℕ) (f : Test) (u : ℝ) (z : Residual) :=
  P.c u z ^ n * f (P.x u z) + P.b u z ^ n * f (P.y u z)
def action (n : ℕ) (f : Test) (u : ℝ) := ∫ z, P.eval n f u z ∂P.μ

lemma meval (n : ℕ) (f : Test) (u : ℝ) : Measurable (P.eval n f u) := by
  unfold eval c b x y A B same cross Q V
  fun_prop

lemma eval_bound (n : ℕ) (f : Test) (u : ℝ) {z : Residual}
    (hs : 0 ≤ z.1.1) (hu : 0 ≤ z.1.2) : ‖P.eval n f u z‖ ≤ ‖f‖ + ‖f‖ := by
  obtain ⟨a,b,m⟩ := P.range u hs hu
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (pow_nonneg a n),Real.norm_of_nonneg (pow_nonneg b n)]
  exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ a (by linarith))).trans
    (f.norm_coe_le_norm _)) ((mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ b (by linarith))).trans (f.norm_coe_le_norm _))

lemma ieval (n : ℕ) (f : Test) (u : ℝ) : Integrable (P.eval n f u) P.μ :=
  .of_bound (P.meval n f u).aestronglyMeasurable _
    (P.valid.mono fun _ h => P.eval_bound n f u h.1 h.2.1)

lemma split {f : Bool × Residual → ℝ} (mf : Measurable f) (i : Integrable f P.both) :
    (∫ z, f z ∂P.both) = ∫ z, f (tag true z) + f (tag false z) ∂P.μ := by
  obtain ⟨a,b⟩ := integrable_add_measure.mp i
  have c := (integrable_map_measure mf.aestronglyMeasurable (mt true).aemeasurable).mp a
  have d := (integrable_map_measure mf.aestronglyMeasurable (mt false).aemeasurable).mp b
  rw [both,integral_add_measure a b,
    integral_map (mt true).aemeasurable mf.aestronglyMeasurable,
    integral_map (mt false).aemeasurable mf.aestronglyMeasurable]
  exact (integral_add c d).symm

lemma one (f : Test) (u : ℝ) : P.branch.K f u = P.action 1 f u := by
  refine (P.split (f := fun z => |P.branch.c u z| * f (P.branch.next u z)) ((continuous_abs.measurable.comp (P.branch.mc u)).mul
    (f.continuous.measurable.comp (P.branch.mn u))) (P.branch.K_int f u)).trans ?_
  apply integral_congr_ae
  filter_upwards [P.valid] with z h
  obtain ⟨a,b,_⟩ := P.range u h.1 h.2.1
  simp only [branch,tag,coeff,next,eval,Bool.false_eq_true,↓reduceIte,abs_neg,
    abs_of_nonneg a,abs_of_nonneg b,pow_one]

lemma two (f : Test) (u : ℝ) : P.branch.J f u = P.action 2 f u := by
  refine (P.split (f := fun z => P.branch.c u z ^ 2 * f (P.branch.next u z)) (((P.branch.mc u).pow_const 2).mul
    (f.continuous.measurable.comp (P.branch.mn u))) (P.branch.J_int f u)).trans ?_
  apply integral_congr_ae
  exact .of_forall fun z => by simp [branch,tag,coeff,next,eval]

theorem signed (f : Test) (u : ℝ) : P.branch.L f u =
    ∫ z, P.c u z * f (P.x u z) - P.b u z * f (P.y u z) ∂P.μ := by
  refine (P.split (P.branch.mt f u) (P.branch.it f u)).trans ?_
  exact integral_congr_ae (.of_forall fun z => by simp [Branch.term,branch,tag,coeff,next,sub_eq_add_neg])

lemma opposite_branch (h : P.μ {z | 0 < z.1.2} ≠ 0) : Nonempty P.branch.Opposite := by
  have m : ∀ᵐ z ∂P.both, z ∈ P.both.support := Measure.support_mem_ae
  have r := ae_of_ae_map (mt false).aemeasurable (ae_add_measure_iff.mp m).2
  obtain ⟨z,(j : 0 < z.1.2),s,v,l⟩ :=
    ((frequently_ae_mem_iff.mpr h).and_eventually (r.and P.valid)).exists
  have d := P.dp
  have q := P.qp
  have t : ∀ᶠ p in 𝓝 (tag false z), p.1 = false :=
    (continuous_fst.tendsto (tag false z)).eventually (p := fun b => b = false) (show ∀ᶠ b in 𝓝 false, b = false by simp [nhds_discrete])
  refine ⟨⟨tag false z,s,z.2,P.q/z.1.2+z.1.1,P.d,l.2,by positivity,d,?_,?_,?_,?_⟩⟩
  · intro u
    change -(P.b u z) < 0
    unfold b cross Q V
    exact neg_neg_of_pos (by positivity)
  · intro u
    change P.y u z = _
    unfold y opposite B Q V
    congr 1
    field_simp
    ring
  · intro u
    have a : ContinuousAt (fun p : Bool × Residual => -(P.b u p.2)) (tag false z) := by
      unfold b cross Q V tag
      fun_prop (disch := dsimp; positivity)
    exact a.congr (t.mono fun p hp => by simp [branch,coeff,hp])
  · intro u
    have a : ContinuousAt (fun p : Bool × Residual => P.y u p.2) (tag false z) := by
      have e := l.2
      unfold y B Q V tag
      fun_prop (disch := dsimp; positivity)
    exact a.congr (t.mono fun p hp => by simp [branch,next,hp])

end SparseLaw.Slope.LogInsert.Skipped
