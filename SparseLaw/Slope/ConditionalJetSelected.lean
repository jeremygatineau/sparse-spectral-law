module

public import SparseLaw.Slope.ConditionalJetBridge

@[expose] public section


/-! # The selected law on the common surviving tree -/
open MeasureTheory ProbabilityTheory Set Finset Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival.Corner.Trial
open PoissonLaw Stationary Slightly Slightly.ConditionalJet
local notation "E" => ENNReal.ofReal
variable {d : ℝ≥0} {D : ℝ} (T : Trial d D)

def tilt := T.δ / ((d:ℝ)^2*T.q)

def delay (j : ℕ) (y : ℝ) := ((d:ℝ)*T.q)⁻¹^j * y

lemma delayed : T.Z.law = Measure.sum fun j : ℕ =>
    E (T.params.length j) • T.branchLaw.map (T.delay j) := by
  have f : Measurable (dilate d T.q) := by unfold dilate; fun_prop
  have m (j) : Measurable (T.delay j) := by unfold delay; fun_prop
  have i : T.delay 0 = id := by ext; simp [delay]
  have e (j) : T.delay j ∘ dilate d T.q = T.delay (j+1) := by
    ext; simp only [delay,Function.comp_apply,dilate,div_eq_inv_mul,pow_succ,mul_assoc]
  have g (j) : dilate d T.q ∘ T.delay j = T.delay (j+1) := by
    ext; simp only [delay,Function.comp_apply,dilate,div_eq_inv_mul,pow_succ',mul_assoc]
  rw [(geometric_map T.params.lt f m i e g).mp T.detach_normalized]
  congr 1
  funext j
  rw [Parameters.length,mul_comm (1-T.params.r),ENNReal.ofReal_mul (pow_nonneg T.params.rp _),
    ENNReal.ofReal_pow T.params.rp]

lemma output_eq (k : ℕ × ℕ) (j : ℕ) (z : Parameters.Lists) :
    T.params.output T.w T.tilt (Parameters.label (k,j),z) = T.delay j (T.vertex k z) := by
  let A := ∑ i ∈ range k.1, z.1 i
  let B := ∑ i ∈ range k.2, z.2 i
  have p := T.dp
  have q := T.qp
  have e : 1 + T.tilt*A*B = (T.q + T.δ*(B/d)*(A/d))/(T.q:ℝ) := by
    unfold tilt
    field_simp
  have gain : T.params.gain T.w (Parameters.label (k,j)) = ((d:ℝ)*T.q)⁻¹^(j+1) := by
    rw [T.price]
    rfl
  change T.params.gain T.w (Parameters.label (k,j)) * A / (1+T.tilt*A*B) = _
  rw [gain,e,div_div_eq_mul_div]
  simp only [delay,vertex,Function.comp_apply,Prod.map,Prod.swap,PoissonLaw.update,
    inputSum,PoissonMoments.input,zero_add]
  change _ = ((d:ℝ)*T.q)⁻¹^j * (A/d/(T.q + T.δ*(B/d)*(A/d)))
  rw [← mul_div_assoc,pow_succ]
  field_simp

lemma selected_stationary : T.params.StationaryLaw T.w T.tilt T.Z.law := by
  let F := T.params.output T.w T.tilt
  have m : Measurable F := by
    apply measurable_from_prod_countable_right
    intro l
    unfold F Parameters.output
    dsimp only
    fun_prop
  refine ⟨m,?_⟩
  change (T.params.law.prod T.lists).map F = _
  rw [Parameters.law,Measure.prod_sum_left,Measure.map_sum m.aemeasurable,T.delayed]
  ext A hA
  rw [Measure.sum_apply _ hA,tsum_prod',tsum_comm,Measure.sum_apply _ hA]
  apply tsum_congr
  intro j
  have md : Measurable (T.delay j) := by unfold delay; fun_prop
  rw [branchLaw,Measure.map_sum md.aemeasurable,smul_apply,smul_eq_mul,
    Measure.sum_apply _ hA,← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro k
  rw [Measure.prod_smul_left,Measure.dirac_prod,Measure.map_smul _ m.aemeasurable,
    Measure.map_map m (by fun_prop),Measure.map_smul _ md.aemeasurable,
    Measure.map_map md (T.vertex_meas k),smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
    Parameters.prob,ENNReal.ofReal_mul (T.params.count_nn k),mul_comm (E (T.params.count k)),
    mul_assoc]
  rw [show F ∘ Prod.mk (Parameters.label (k,j)) = T.delay j ∘ T.vertex k from funext (T.output_eq k j)]

lemma tilt_bound : 0 ≤ T.tilt ∧ T.tilt ≤ T.δ := by
  have a := T.dp
  have b := T.qp
  have c := T.dpow
  have j := (div_lt_iff₀ a).mp T.high
  refine ⟨by unfold tilt; positivity,div_le_self c.le ?_⟩
  rw [sq,mul_assoc,mul_comm (d:ℝ) (T.q:ℝ)]
  exact one_le_mul_of_one_le_of_one_le T.hd.le j.le

lemma lp_four {M : ℝ} (p : 1 ≤ M) (h : moment T.Z 4 ≤ M) :
    lpNorm id 4 T.Z.law ≤ M := by
  have m := T.zm.lp (by norm_num : 4 ≠ 0)
  have b : lpNorm id (4:ℕ) T.Z.law ^ 4 = moment T.Z 4 := by
    rw [AmplitudeEdge.lpNorm_pow (by norm_num : 4 ≠ 0) m.aestronglyMeasurable]
    simp only [moment,id_eq,(show Even 4 from ⟨2,rfl⟩).pow_abs]
  have k := le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (zero_le_one.trans p)
    (b.trans_le (h.trans (le_self_pow₀ p (by norm_num : 4 ≠ 0))))
  simpa using k

/-- The selected, normalized surviving law is realized on the same
label sequence throughout a degree-uniform positive width interval. -/
theorem selected_tree (D : ℝ) (cap : 1 < D) :
    ∃ η > (0:ℝ), ∀ {d : ℝ≥0} (T : Trial d D), T.w ≤ η →
      ∃ Y, MeasurePreserving Y T.params.env T.Z.law ∧
        Y =ᵐ[T.params.env] T.params.iterate T.w T.tilt Y := by
  obtain ⟨M,p,h⟩ := uniform D 4
  obtain ⟨r,rp,_,_,a⟩ := trial_bounds D
  have e := Real.coe_toNNReal D (zero_le_one.trans cap.le)
  obtain ⟨τ,t,c⟩ := Parameters.common_tree D.toNNReal (by rwa [e]) M
  let B := Parameters.fee D.toNNReal M
  have bp : 0 ≤ B := mul_nonneg (add_nonneg (Parameters.budget_nn _ _ _) zero_le_one) (sq_nonneg _)
  refine ⟨min r (τ/(2*(B+1))),lt_min rp (by positivity),?_⟩
  intro d S z
  obtain ⟨l,u⟩ := le_min_iff.mp z
  have small : S.tilt*B ≤ τ := by
    have q := (le_div_iff₀ (by positivity)).mp u
    have k := S.tilt_bound.2.trans (a S l).2.2.1
    linarith only [mul_le_mul_of_nonneg_right k bp,q,S.wp]
  exact c S.params (by rw [e]; exact S.upper) S.w
    ⟨S.wp.le,by rw [e]; exact S.small⟩ S.tilt S.tilt_bound.1 small S.Z.law
    S.selected_stationary (S.xp.active.mono fun _ k => k.le)
    (by simpa using S.zm.lp (by norm_num : 4 ≠ 0)) (S.lp_four p (h S).2)

end SparseLaw.Slope.Survival.Corner.Trial
