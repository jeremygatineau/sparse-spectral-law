module

public import SparseLaw.Slope.ConditionalJetClosed

@[expose] public section


/-! # The mixed count at the zero-width scalar column -/
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slightly.ConditionalJet.Parameters
open Stationary.Tree AmplitudeEdge PoissonMoments

variable (P : Parameters)

set_option maxHeartbeats 500000 in
lemma mixed_sum : HasSum (fun z : ℕ × ℕ => P.count z * ((z.1:ℝ)*z.2))
    ((P.d*P.s)^2/P.mass) := by
  have a := hasSum_count P.intensity
  have p : 0 ≤ fun n : ℕ => poissonWeight P.intensity n * (n:ℝ) :=
    fun _ => mul_nonneg poissonWeight_nonneg (Nat.cast_nonneg _)
  have h := (a.mul a (a.summable.mul_of_nonneg a.summable p p)).div_const P.mass
  rw [sq]
  refine h.congr_fun ?_
  rintro ⟨k,l⟩
  unfold count
  split
  next e =>
    simp only [Prod.mk.injEq] at e
    rcases e with rfl|⟨rfl,rfl⟩ <;> simp
  ring

theorem mixed : Mean P.law (fun l => P.gain 0 l * ((l.1:ℝ)*l.2.1))
    (P.d/(2-P.s)) := by
  have p := P.dp
  have s := P.hs
  have h := P.lt.trans P.hd
  have q := sub_pos.mpr h
  have a := sub_pos.mpr P.lt
  have b := sub_pos.mpr P.survival_lt
  have e : P.d-P.r = P.d*P.s*(2-P.s) := by unfold r skipProb; ring
  let g (j : ℕ) := P.length j * P.d⁻¹^(j+1)
  have pos (j) : 0 ≤ g j := mul_nonneg (P.length_nn j) (by positivity)
  have f : HasSum g ((1-P.r)/(P.d-P.r)) := by
    have r := P.rp
    have t := (hasSum_geometric_of_lt_one (show 0 ≤ P.r/P.d by positivity)
      ((div_lt_one p).mpr h)).mul_left ((1-P.r)/P.d)
    rw [one_sub_div p.ne',inv_div] at t
    have eq : (1-P.r)/P.d * (P.d/(P.d-P.r)) = (1-P.r)/(P.d-P.r) := by field_simp
    rw [eq] at t
    refine t.congr_fun fun j => ?_
    unfold g
    rw [length,pow_succ,div_pow,inv_pow]
    field_simp
  have t := P.mixed_sum.mul f (P.mixed_sum.summable.mul_of_nonneg f.summable
    (fun z => mul_nonneg (P.count_nn z) (by positivity)) pos)
  rw [show (P.d*P.s)^2/P.mass*((1-P.r)/(P.d-P.r)) = P.d/(2-P.s) by
    rw [mass,e]
    have : 0 < 2-P.s := by linarith
    field_simp] at t
  refine P.expect (by intro l; simp only [gain,mul_zero,sub_zero,mul_one]; positivity)
    (t.congr_fun fun z => ?_)
  simp only [prob,g,label,gain,mul_zero,sub_zero,mul_one]
  ring

lemma lower_mixed : (1:ℝ)/2 ≤ P.d/(2-P.s) := by
  rw [le_div_iff₀ (by linarith only [P.survival_lt])]
  linarith only [P.hd,P.hs]

variable {Y : Forest Label → ℝ}

lemma sum_mean (m : Measurable Y) (i : Integrable Y P.env)
    (u : (∫ z, Y z ∂P.env) = 1) (b : Bool) (k : ℕ) :
    (∫ w, childSum Y b k w ∂P.env) = k := by
  have c := (children P.law m b).2
  have h (j) := (c j).integrable_iff.mpr i
  have e (j) := (c j).integral_eq.trans u
  simp only [childSum,integral_finsetSum _ (fun j _ => h j),e,sum_const,card_range,
    nsmul_eq_mul,mul_one]

lemma second_lower (m : Measurable Y) (i : MemLp Y 2 P.env)
    (u : (∫ z, Y z ∂P.env) = 1) (k : ℕ) :
    (k:ℝ) ≤ ∫ w, childSum Y true k w ^ 2 ∂P.env := by
  have b : MemLp (childSum Y true k) 2 P.env :=
    memLp_finsetSum _ fun j _ => ((children P.law m true).2 j).memLp_iff.mpr i
  have e := P.sum_mean m (i.integrable (by norm_num)) u true k
  have a := b.integrable (by norm_num)
  have c : Integrable (fun w => childSum Y true k w ^ 2) P.env := by
    simpa [sq] using! b.integrable_mul b
  have v := integral_mono ((a.const_mul (2*k:ℝ)).sub (integrable_const ((k:ℝ)^2))) c
    (fun w => by dsimp; nlinarith [sq_nonneg (childSum Y true k w - k)])
  simp only [Pi.sub_apply] at v
  rw [integral_sub (a.const_mul _) (integrable_const _),integral_const_mul,e,integral_const,
    probReal_univ,one_smul] at v
  have j : (k:ℝ) ≤ (k:ℝ)^2 := by exact_mod_cast (show k ≤ k^2 by nlinarith)
  linarith

end SparseLaw.Slightly.ConditionalJet.Parameters
