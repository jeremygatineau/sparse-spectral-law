module

public import SparseLaw.Slope.SharedTree

@[expose] public section


/-! # Closedness of the vector recursion

Extract the law of one vector of input sums. Its independent product
and the continuous update determine the output limit. Every projection
of the input limit is then identified by the scalar Poisson exponent.
-/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival.Shared
open PoissonLaw Stationary Stationary.Tree Slightly

variable {I : Type} [Fintype I] {d : ℝ≥0} (hd : 1 < (d:ℝ)) (q : I → Price)
    {v : ℕ → ℝ} (p : ∀ n, 0 < v n) (V : Tendsto v atTop (𝓝 0))

def observe (i : I) (z : Marks I) := z i
omit [Fintype I] in
lemma observe_cont (i : I) : Continuous (observe i) := continuous_apply i

include hd p V in
omit [Fintype I] in
lemma marginal_limit (i : I) :
    Tendsto (fun n => (joint d q (v n)).map (observe i)) atTop (𝓝 (pm (law hd (q i)))) := by
  have T : Tendsto (fun n => ((q i:ℝ),v n)) atTop (𝓝[quadrant] ((q i:ℝ),0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds V,
      .of_forall fun n => ⟨(q i).2.1,p n⟩⟩
  refine ((spec hd (q i)).2.comp T).congr fun n => ?_
  exact Subtype.ext ((field_eq (zero_lt_one.trans hd)
    (show ((q i:ℝ),v n) ∈ quadrant from ⟨(q i).2.1,p n⟩)).trans
    (coordinate_law q (zero_lt_one.trans hd) (p n) i).symm)

include hd p V in
lemma projected_limit {A : ProbabilityMeasure (Marks I)}
    (L : Tendsto (fun n => joint d q (v n)) atTop (𝓝 A)) (L' : StrongDual ℝ (Marks I)) :
    Tendsto (fun n => (input d q (v n)).map L') atTop
      (𝓝 (pm (mixture d 0 (project A L')))) := by
  have E : Tendsto (fun n => L' (fun _ => v n)) atTop (𝓝 0) := by
    have T : Tendsto (fun n (_ : I) => v n) atTop (𝓝 (0 : Marks I)) :=
      tendsto_pi_nhds.mpr fun _ => V
    simpa only [Function.comp_def,map_zero] using (L'.continuous.tendsto _).comp T
  have J := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ L L'.continuous
  have T := input_limit (a := project A L') (m := fun n => project (joint d q (v n) : Measure (Marks I)) L')
    (ds := fun _ => d) (v := fun n => L' (fun _ => v n)) (η := 0)
    (zero_lt_one.trans hd) tendsto_const_nhds E J
  exact T.congr fun n => Subtype.ext (projection q (zero_lt_one.trans hd) (p n) L').symm

include hd p V in
lemma input_marginal (i : I) :
    Tendsto (fun n => (input d q (v n)).map (observe i)) atTop
      (𝓝 (pm (mixture d 0 (law hd (q i))))) := by
  let L : StrongDual ℝ (Marks I) := ContinuousLinearMap.proj i
  have T := input_limit (a := law hd (q i)) (m := fun n => project (joint d q (v n) : Measure (Marks I)) L)
    (ds := fun _ => d) (zero_lt_one.trans hd) tendsto_const_nhds V (marginal_limit hd q p V i)
  exact T.congr fun n => Subtype.ext (projection q (zero_lt_one.trans hd) (p n) L).symm

def safe (w : Marks I × Marks I) : Marks I :=
  fun i => w.2 i / ((q i:ℝ)+max 0 (w.1 i*w.2 i))

omit [Fintype I] in
lemma safe_cont : Continuous (safe q) := by
  apply continuous_pi
  intro i
  have m : Continuous (fun z : Marks I × Marks I => (q i:ℝ) + max 0 (z.1 i*z.2 i)) := by fun_prop
  have n : Continuous (fun z : Marks I × Marks I => z.2 i) := by fun_prop
  exact n.div m (fun _ => (add_pos_of_pos_of_nonneg (q i).2.1 (le_max_left ..)).ne')

def nonnegative (I : Type) := {z : Marks I | ∀ i, 0 ≤ z i}

omit [Fintype I] in
lemma closed_marks : IsClosed (nonnegative I) := by
  rw [show nonnegative I = ⋂ i, observe i ⁻¹' Ici 0 by ext; simp [nonnegative,observe]]
  exact isClosed_iInter fun i => isClosed_Ici.preimage (observe_cont i)

omit [Fintype I] in
lemma safe_eq {B : ProbabilityMeasure (Marks I)}
    (h : ∀ᵐ z ∂(B : Measure (Marks I)), z ∈ nonnegative I) :
    (B.prod B).map (safe q) = (B.prod B).map (update (prices q)) := by
  apply Subtype.ext
  apply Measure.map_congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,Measure.quasiMeasurePreserving_snd.ae h]
    with z a b
  ext i
  simp [safe,update,message,prices,max_eq_right (mul_nonneg (a i) (b i))]

include hd p V in
theorem closed {B : ProbabilityMeasure (Marks I)} (L : Tendsto (fun n => input d q (v n)) atTop (𝓝 B)) :
    ∃ A : ProbabilityMeasure (Marks I), Tendsto (fun n => joint d q (v n)) atTop (𝓝 A) ∧
      StationaryAt d (prices q) A ∧ ∀ i, (A : Measure (Marks I)).map (observe i) = (law hd (q i)).law := by
  let b := fun n => input d q (v n)
  have e n : ∀ᵐ z ∂(b n : Measure (Marks I)), z ∈ nonnegative I := by
    refine (ae_map_iff (input_meas q (zero_lt_one.trans hd) (p n) true).aemeasurable
      closed_marks.measurableSet).mpr ?_
    exact ae_all_iff.mpr fun i => ((inputs_law (zero_lt_one.trans hd) (q i).2.1 (p n)).positive
      (p n)).mono fun _ h => h.2.le
  have h : ∀ᵐ z ∂(B : Measure (Marks I)), z ∈ nonnegative I := by
    have J := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto L closed_marks
    have K : ∀ n, (b n : Measure (Marks I)) (nonnegative I) = 1 :=
      fun n => (mem_ae_iff_prob_eq_one closed_marks.measurableSet).mp (e n)
    unfold b at K
    have E : (B : Measure (Marks I)) (nonnegative I) = 1 :=
      le_antisymm prob_le_one (by simpa only [K,limsup_const] using J)
    exact (mem_ae_iff_prob_eq_one closed_marks.measurableSet).mpr E
  let A := (B.prod B).map (safe q)
  have T : Tendsto (fun n => joint d q (v n)) atTop (𝓝 A) := by
    have U := (ProbabilityMeasure.continuous_prod.tendsto _).comp (L.prodMk_nhds L)
    refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ U (safe_cont q)).congr fun n => ?_
    exact (safe_eq q (e n)).trans (Subtype.ext (output q (zero_lt_one.trans hd) (p n)))
  refine ⟨A,T,?_,fun i => congrArg ProbabilityMeasure.toMeasure
    (tendsto_nhds_unique (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ T (observe_cont i))
      (marginal_limit hd q p V i))⟩
  have eq : (B : Measure (Marks I)) = sums d d A := by
    apply Measure.ext_of_charFunDual
    funext W
    have E := tendsto_nhds_unique (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ L W.continuous)
      (projected_limit hd q p V T W)
    rw [charFunDual_eq_charFun_map_one,charFunDual_eq_charFun_map_one,projected]
    exact congrArg (fun P : ProbabilityMeasure ℝ => charFun (P : Measure ℝ) 1) E
  unfold StationaryAt
  rw [← eq]
  exact congrArg ProbabilityMeasure.toMeasure (safe_eq q h).symm

end SparseLaw.Slope.Survival.Shared
