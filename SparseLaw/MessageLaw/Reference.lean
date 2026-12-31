module

public import SparseLaw.MessageLaw.ReferenceTree
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section
namespace SparseLaw.MessageLaw
open Stationary.Tree

open Reference

private lemma center_action (P : FiniteLaw) (J : Jet) :
    P.E (center J) = P.E J.val - J.val 0 := by
  calc
    _ = P.E (fun x => J.val x - J.val 0) :=
      P.congr fun x hx => by simp [center, max_eq_left hx]
    _ = _ := by rw [P.sub, P.const]

private lemma radial_eq {d : ℝ≥0} {q v : ℝ} (hd : 0 < (d:ℝ)) (hq : 0 < q) (hv : 0 < v) :
    (∫ w, q/(q+(inputs d q v).U w*(inputs d q v).V w) ∂poisson d) =
      Stationary.regularized d q v := by
  let p := inputs d q v
  have law := inputs_law hd hq hv
  have i : Integrable (p.R q) (poisson d) := by
    have m := (law.product hd hq hv).int
    refine .of_bound (m.aemeasurable.div (aemeasurable_const.add m.aemeasurable)
      |>.aestronglyMeasurable) 1 ?_
    filter_upwards [law.positive hv] with w hw
    have hu := hw.1
    have hvv := hw.2
    change ‖(inputs d q v).U w * (inputs d q v).V w /
      (q+(inputs d q v).U w*(inputs d q v).V w)‖ ≤ 1
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  rw [← (realization hd).regularized_eq hd hq hv]
  change _ = 1 - ∫ w, p.R q w ∂poisson d
  calc
    _ = ∫ w, 1 - p.R q w ∂poisson d := by
      apply integral_congr_ae
      filter_upwards [law.positive hv] with w hw
      have hu := hw.1
      have hvv := hw.2
      unfold Stationary.Inputs.R p
      field_simp
      ring
    _ = _ := by rw [integral_sub (integrable_const _) i, integral_const, probReal_univ, one_smul]

/-- Uniform fixed-point and radial errors for a rounded stationary reference law. -/
theorem stationary_reference_error {d : ℝ≥0} {l M : ℝ}
    (hd : 1 < (d : ℝ)) (hl : 0 < l) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 * (d : ℝ) ≤ n → ∀ q v : ℝ, ∀ hq : l ≤ q,
      0 < v → v ≤ 1 →
      (∫ w, stationary d q v w ^ 2 ∂poisson d) ≤ M →
      (∫ w, stationary d q v w ^ 4 ∂poisson d) ≤ M →
      ∀ L : ListParams n, L.d = (d : ℝ) → L.v = v →
      ∀ (P : FiniteLaw) (r : ℝ → ℝ), Measurable r → (Set.range r).Finite →
      (∀ x, 0 ≤ r x) →
      (∀ᵐ w ∂poisson d, r (stationary d q v w) ≤ stationary d q v w ∧
        stationary d q v w ≤ r (stationary d q v w) + 1/n) →
      (∀ g : ℝ → ℝ, (∫ w, g (r (stationary d q v w)) ∂poisson d) = P.E g) →
      (∀ k : ℕ, P.E (fun x => x ^ k) ≤ ∫ w, stationary d q v w ^ k ∂poisson d) →
      let R := L.list (fun _ => P)
      disc (update q (hl.trans_le hq) R R) P ≤ C/n ∧
      |R.E (fun s => R.E (fun u => q/(q+u*s))) - Stationary.regularized d q v| ≤ C/n := by
  obtain ⟨D,hD,approx⟩ := stationary_list_error hd hM
  obtain ⟨H,hH,restore⟩ := ListParams.restore d hd 4 (by decide) 1 (1+M)
    zero_lt_one (by positivity)
  let k := 1+1/l
  let A := 4*k^3
  let B := (1+1:ℝ)/(d:ℝ)^(4-1:ℕ)*M + H + (1+M+1)
  let K := A*(2+B)+A*(1+B)
  have hd0 := zero_lt_one.trans hd
  have hk : 1 ≤ k := le_add_of_nonneg_right (by positivity)
  have ha : 0 < A := by unfold A k; positivity
  have hb : 0 < B := by unfold B; positivity
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K*D+(1+2*(1+M)), by positivity, ?_⟩
  intro n hn q v hq hv hv' m2 m4 L ld lv P r mr fr nr er e moments R
  have hn0 : (0:ℝ) < n := by linarith
  have qp := hl.trans_le hq
  have kq : 1/q ≤ k := (one_div_le_one_div_of_le hl hq).trans
    (le_add_of_nonneg_left zero_le_one)
  have law := inputs_law hd0 qp hv
  have mx : (∫ w, (inputs d q v).X q w ∂poisson d) ≤ 1+M := by
    have ix : Integrable ((inputs d q v).X q) (poisson d) := by
      simpa using law.power qp hv 1
    have i2 := law.power qp hv 2
    have b := integral_mono ix ((integrable_const (1:ℝ)).add i2) (fun w => by
      change (inputs d q v).X q w ≤ 1+(inputs d q v).X q w ^ 2
      nlinarith [sq_nonneg ((inputs d q v).X q w - 1)])
    simp only [Pi.add_apply] at b
    rw [integral_add (integrable_const _) i2, integral_const, probReal_univ, one_smul] at b
    refine b.trans (add_le_add_right (le_trans (le_of_eq ?_) m2) _)
    exact integral_congr_ae ((stationary_eq hd0 qp hv).symm.mono fun _ hw => congrArg (·^2) hw)
  have pm : P.E id ≤ 1+M := by
    have b := P.mono (f := id) (g := fun x => 1+x^2) fun x _ => by
      simp only [id_eq]; nlinarith [sq_nonneg (x-1)]
    rw [P.add, P.const] at b
    exact b.trans (add_le_add_right ((moments 2).trans m2) _)
  have avg : ∀ f : ℝ → ℝ, (∑ _ : Fin n, P.E f)/(n:ℝ) = P.E f := by
    intro f
    simp [hn0.ne']
  have four : R.E (fun x => x^4) ≤ B := by
    have b := restore L ld (lv.trans_le hv') (fun _ => P) ((avg id).trans_le pm)
    rw [avg] at b
    refine b.trans ?_
    unfold B
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    gcongr
    exact (moments 4).trans m4
  have close : Close R ((poisson d).map (inputs d q v).V) (D/n) := by
    intro f mf bf lip
    rw [integral_map law.copies.aemeasurable_snd mf.aestronglyMeasurable]
    exact approx n hn q v qp hv hv' m2 L ld lv P r mr fr nr er e f mf bf lip
  have bm : 1+M+1 ≤ B := le_add_of_nonneg_left (by positivity)
  have compare {F : ℝ → ℝ → ℝ} (t : Test F A) := tree_pair hd0 qp hv hv' mx four hb bm ha (by positivity : 0 ≤ D/n) close t
  rw [add_div, mul_div_assoc]
  constructor
  · apply disc_le
    intro J h
    have b := compare (jet_test qp kq hk h)
    have a := rounding hd0 qp hv mx mr nr er e h
    let Q := update q qp R R
    change |Q.E (center J) - ∫ w, center J ((inputs d q v).X q w) ∂poisson d| ≤ K*(D/n) at b
    have c := (abs_sub_le _ _ _).trans (add_le_add b a)
    rw [center_action, center_action, sub_sub_sub_cancel_right] at c
    exact c
  · rw [← radial_eq hd0 qp hv]
    exact (compare (radial_test qp kq hk)).trans (le_add_of_nonneg_right (by positivity))

end SparseLaw.MessageLaw
