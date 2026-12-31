module

public import SparseLaw.Slope.StarUpper

@[expose] public section


/-! # The three-live-input estimate on a stationary joint selection

Pass the full positive-width comparison to the limit, then keep just
the three surviving inputs. The star probability and three factors of
survival are kept explicit for the change to window coordinates.
-/
open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival.StarBound
open Stationary Stationary.Tree Flow Shared Slightly
local notation "E" => ENNReal.ofReal

variable {d : ℝ≥0} {q : Fin 2 → Price} {v : ℕ → ℝ}
    {A Z : ProbabilityMeasure Mark} {s : ℝ}

lemma live_part (H : Common (I := Fin 2) s A Z) (d : ℝ≥0) (q : Fin 2 → Price) :
    E s ^ 3 * meanLoss d q 0 Z ≤ meanLoss d q 0 A := by
  have t : E s • (Z : Measure Mark) ≤ (A : Measure Mark) :=
    le_trans (fun S => by rw [add_apply]; exact le_add_self) H.mixture.ge
  have J := Measure.prod_mono (Measure.prod_mono t t) t
  simp only [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul] at J
  rw [← sq,← pow_succ'] at J
  have h := lintegral_mono' J (le_refl (fun z => E (cost d q (0,z))))
  rw [lintegral_smul_measure] at h
  exact h

def trial (v : ℝ) (A : ProbabilityMeasure Mark) := (diracProba v).prod ((A.prod A).prod A)

lemma test_mean (hd : 0 < (d:ℝ)) (q : Fin 2 → Price) (v : ℝ) (A : ProbabilityMeasure Mark) :
    (∫⁻ w, E (cost d q w) ∂(trial v A : Measure Data)) = meanLoss d q v A := by
  change (∫⁻ w, E (cost d q w) ∂(Measure.dirac v).prod (three (A : Measure Mark))) = _
  unfold three
  rw [Measure.dirac_prod,lintegral_map (cost_meas hd q).ennreal_ofReal (by fun_prop)]
  rfl

lemma fatou (hd : 0 < (d:ℝ)) (V : Tendsto v atTop (𝓝 0))
    (L : Tendsto (fun n => joint d q (v n)) atTop (𝓝 A)) :
    weight d * meanLoss d q 0 A ≤
      liminf (fun n => weight d * meanLoss d q (v n) (joint d q (v n))) atTop := by
  have P : Tendsto (fun n => trial (v n) (joint d q (v n))) atTop (𝓝 (trial 0 A)) :=
    (ProbabilityMeasure.continuous_prod.tendsto _).comp
      (((continuous_diracProba.tendsto _).comp V).prodMk_nhds
        ((ProbabilityMeasure.continuous_prod.tendsto _).comp
          (((ProbabilityMeasure.continuous_prod.tendsto _).comp (L.prodMk_nhds L)).prodMk_nhds L)))
  have h := lower_integral P (cost_meas hd q) (fun z => loss_nn _) (cost_open hd q)
  simp_rw [test_mean hd] at h
  let a := fun n => meanLoss d q (v n) (joint d q (v n))
  have K : liminf (fun _ : ℕ => weight d) atTop * liminf a atTop ≤
      liminf (fun n => weight d*a n) atTop := ENNReal.le_liminf_mul
  rw [liminf_const] at K
  exact (mul_le_mul_right h (weight d)).trans K

lemma weight_eq (d : ℝ≥0) : weight d = E (exp (-(2*(d:ℝ)))*(d:ℝ)^3/2) := by
  rw [weight,poissonMeasure_singleton_eq,poissonMeasure_singleton_eq,
    ← ENNReal.ofReal_mul poissonWeight_nonneg]
  unfold poissonWeight
  rw [show -(2*(d:ℝ)) = -(d:ℝ)+ -(d:ℝ) by ring,exp_add]
  congr 1
  norm_num [Nat.factorial]
  ring

theorem selected_bound (hd : 1 < (d:ℝ)) (q : Fin 2 → Price) {F : ℝ → ℝ}
    (H : ∀ i, Tendsto (regularized d (q i)) (𝓝[>] (0:ℝ)) (𝓝 (F (q i)))) :
    ∃ A Z : ProbabilityMeasure Mark, StationaryAt d (prices q) A ∧
      Common (I := Fin 2) (1-chi d) A Z ∧ (∀ i, (Z : Measure Mark).map (observe i) = (liveLaw hd (q i)).law) ∧
      weight d * (E (1-chi d)^3 * meanLoss d q 0 Z) ≤
        E ((F (q 0)-F (q 1))*log ((q 0:ℝ)/(q 1:ℝ))) := by
  let v := fun n : ℕ => 1/((n:ℝ)+1)
  have p n : 0 < v n := by unfold v; positivity
  have V : Tendsto v atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨A,φ,m,L,T,M⟩ := selection hd q p V
  have R := V.comp m.tendsto_atTop
  obtain ⟨Z,J,S⟩ := common_flags hd (v := v ∘ φ) (fun n => p _) R L M
  refine ⟨A,Z,T,J,S,?_⟩
  have W : Tendsto (v ∘ φ) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨R,.of_forall fun _ => p _⟩
  have B := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    ((((H 0).comp W).sub ((H 1).comp W)).mul_const (log ((q 0:ℝ)/(q 1:ℝ))))
  have k := zero_lt_one.trans hd
  refine ((mul_le_mul_right (live_part J d q) (weight d)).trans (fatou k R L)).trans ?_
  exact (liminf_le_liminf (.of_forall fun n => positive_width k q (p (φ n)))).trans_eq B.liminf_eq

end SparseLaw.Slope.Survival.StarBound
