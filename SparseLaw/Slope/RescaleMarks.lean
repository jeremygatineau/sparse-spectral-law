module

public import SparseLaw.Slope.ChangingAtom

@[expose] public section


/-! # The same divisor for two different degrees

Let λ=d′/d and α=√λ. At the reference degree use live probability
λs′ and divide each live mark by α. The input sums then have the law
of α times the sums at degree d′. The price in these units is λp′.
-/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert
open PoissonLaw Survival
namespace Base
variable (b c : Base)
def rate := (c.d:ℝ)/b.d
def scaleMark := Real.sqrt (b.rate c)
lemma rate_pos : 0 < b.rate c := div_pos c.dp b.dp
lemma scale_pos : 0 < b.scaleMark c := Real.sqrt_pos.mpr (b.rate_pos c)
lemma scale_sq : b.scaleMark c ^ 2 = b.rate c := Real.sq_sqrt (b.rate_pos c).le
lemma degree_ratio : (c.d:ℝ) = b.rate c * b.d := (div_mul_cancel₀ _ b.dp.ne').symm
def scaled (z : ℝ × ℝ) := (b.scaleMark c*z.1,b.scaleMark c*z.2)
lemma scaled_meas : Measurable (b.scaled c) := by unfold scaled; fun_prop

def anchored : Probe b where
  q := b.rate c * c.q
  hq := mul_pos (b.rate_pos c) c.hq
  pair := c.pair.map (b.scaled c)
  prob := (Measure.isProbabilityMeasure_map_iff (b.scaled_meas c).aemeasurable).mpr inferInstance
  nn := by
    refine (ae_map_iff (b.scaled_meas c).aemeasurable
      (show MeasurableSet {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2} by measurability)).mpr ?_
    exact c.nn.mono fun _ h =>
      ⟨mul_nonneg (b.scale_pos c).le h.1,mul_nonneg (b.scale_pos c).le h.2⟩

variable {s : ℝ} {y : RealLaw} (H : Split s c.a y) (h : b.rate c*s ∈ Ioc (0:ℝ) 1)

def adjusted (h : b.rate c*s ∈ Ioc (0:ℝ) 1) (y : RealLaw) :=
  full h (translate (logLaw y) (log (b.scaleMark c)))

include H in
lemma live_adjusted :
    (positive (translate (logLaw y) (log (b.scaleMark c)))).law =
      y.law.map ((b.scaleMark c)⁻¹ * ·) := by
  change ((y.law.map log).map (fun u => u-log (b.scaleMark c))).map exp = _
  rw [Measure.map_map measurable_exp (by fun_prop),
    Measure.map_map (by fun_prop) measurable_log]
  refine Measure.map_congr (H.active.mono fun x hx => ?_)
  simp only [Function.comp_apply,exp_sub,exp_log (b.scale_pos c),exp_log hx,div_eq_inv_mul]

lemma split_adjusted :
    Split (b.rate c*s) (b.adjusted c h y)
      (positive (translate (logLaw y) (log (b.scaleMark c)))) := by
  refine ⟨h.1,h.2,?_,rfl⟩
  exact (ae_map_iff measurable_exp.aemeasurable measurableSet_Ioi).mpr
    (.of_forall fun _ => exp_pos _)

include H in
theorem scaled_input :
    (mixture b.d 0 (b.adjusted c h y)).law = c.inputs.map (b.scaleMark c * ·) := by
  have u : b.d*(b.rate c*s).toNNReal = c.d*s.toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_mul,NNReal.coe_mul,Real.coe_toNNReal _ h.1.le,Real.coe_toNNReal _ H.pos.le,
      b.degree_ratio c]
    ring
  rw [(b.split_adjusted c h).thin,inputs,H.thin,u]
  have : IsProbabilityMeasure
      ((compound (c.d*s.toNNReal) c.d 0 y).law.map (b.scaleMark c * ·)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  apply Measure.ext_of_charFun
  ext1 t
  rw [charFun_map_mul,compound_wave,compound_wave,b.live_adjusted c H,charFun_map_mul]
  have A := b.scale_pos c
  have D := b.dp
  have e : (b.scaleMark c)⁻¹ * (t/b.d) = b.scaleMark c*t/c.d := by
    rw [b.degree_ratio c,← b.scale_sq c]
    field_simp
  simp only [e,mul_zero,Complex.ofReal_zero,zero_mul]

include H in
lemma anchored_eq : b.anchored c = b.insertLaw (b.adjusted c h y)
    (full_nn h _) _ (mul_pos (b.rate_pos c) c.hq) := by
  have i : (b.anchored c).pair =
      (mixture b.d 0 (b.adjusted c h y)).law.prod (mixture b.d 0 (b.adjusted c h y)).law := by
    rw [b.scaled_input c H h,Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
    rfl
  have e {P T : Probe b} (x : P.q = T.q) (v : P.pair = T.pair) : P = T := by
    cases P; cases T; simp_all only
  exact e rfl i

end Base
end SparseLaw.Slope.LogInsert
