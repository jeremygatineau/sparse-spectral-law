module

public import SparseLaw.Slope.MixedPoint
public import SparseLaw.Slope.MixedRadial
public import SparseLaw.Slope.MixedMoving

@[expose] public section


/-! # Translation derivatives on the completion

Translation by t sends a centred point u to the difference at t+u and t.
The ith derivative uses precisely i additional orders in the target.
-/
open MeasureTheory Set Real Filter Topology
open scoped BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert.Weak
variable {m n i : ℕ}

theorem point_induction (P : Law n → Prop) (c : IsClosed {x | P x})
    (a : ∀ x, P (point n x)) (z : P 0) (s : ∀ x y, P x → P y → P (x+y))
    (r : ∀ (t : ℝ) x, P x → P (t • x)) (σ : Law n) : P σ := by
  let S : Submodule ℝ (Law n) :=
    { carrier := {x | P x}
      zero_mem' := z
      add_mem' := fun {x y} => s x y
      smul_mem' := fun t {x} => r t x }
  let V : Law n →L[ℝ] Samples n := (space n).subtypeL
  have h : space n ≤ S.map V.toLinearMap := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨x,rfl⟩
      exact ⟨point n x,a x,rfl⟩
    exact (closed n).isClosedMap_subtype_val _ c
  obtain ⟨y,b,e⟩ := h σ.property
  exact (Law.ext (show y.val = σ.val from e)) ▸ (show P y from b)

lemma jet_test (p : n+i ≤ m) (f : UnitTest m) (t : ℝ) :
    SmoothBound (n+1) (fun u => iteratedDeriv i f.k.val (t+u)) 1 := by
  apply LogPair.translate
  have aux (g : ℝ → ℝ) (j : ℕ) (h : SmoothBound (n+1+j) g 1) :
      SmoothBound (n+1) (iteratedDeriv j g) 1 := by
    induction j generalizing g with
    | zero => simpa using h
    | succ j ih => rw [iteratedDeriv_succ']; exact ih _ h.prime
  exact aux _ i (f.unit.restrict (by omega))

def translated (p : n+i ≤ m) (t : ℝ) (f : UnitTest m) : UnitTest n :=
  ⟨(jet_test p f t).toC1,jet_test p f t⟩

lemma translated_value (p : n+i ≤ m) (t x : ℝ) (f : UnitTest m) :
    anti (translated p t f).k.val x =
      eval f (iteratedDeriv i (point m) (t+x) - iteratedDeriv i (point m) t) := by
  have d (u : ℝ) : HasDerivAt (fun v => eval f (iteratedDeriv i (point m) (t+v)))
      ((translated p t f).k.val u) u := by
    have a := ((point_deriv (show i ≤ m by omega) (t+u)).1.scomp u
      ((hasDerivAt_id' u).const_add t))
    have b := (eval f).hasFDerivAt.comp_hasDerivAt u a
    rw [one_smul,(point_deriv (show i ≤ m by omega) (t+u)).2 f] at b
    exact b
  rw [map_sub]
  simpa only [anti,add_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := x) (fun u _ => d u)
    ((translated p t f).k.val.continuous.intervalIntegrable _ _)

def shift (p : n+i ≤ m) (t : ℝ) : Law n →L[ℝ] Law m :=
  lift (reindex (translated p t)) fun u => by
    have e : reindex (translated p t) (sample n u) =
        (iteratedDeriv i (point m) (t+u) - iteratedDeriv i (point m) t).val :=
      BoundedContinuousFunction.ext (translated_value p t u)
    rw [e]
    exact Law.property _

lemma shift_point (p : n+i ≤ m) (t u : ℝ) :
    shift p t (point n u) = iteratedDeriv i (point m) (t+u) - iteratedDeriv i (point m) t :=
  ext (translated_value p t u)

lemma shift_norm (p : n+i ≤ m) (t : ℝ) (σ : Law n) :
    ‖shift p t σ‖ ≤ ‖σ‖ :=
  norm_le (norm_nonneg _) fun f => eval_norm (translated p t f) _

lemma shift_cont (p : n+i ≤ m) (σ : Law n) : Continuous (fun t => shift p t σ) := by
  have e : Equicontinuous (fun t v => shift p t v) := by
    apply UniformEquicontinuous.equicontinuous
    apply LipschitzWith.uniformEquicontinuous _ 1
    intro t
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    rw [dist_eq_norm,dist_eq_norm,← map_sub,NNReal.coe_one,one_mul]
    exact shift_norm p _ _
  refine continuous_iff_continuousAt.mpr fun x => ?_
  refine point_induction (fun v => Tendsto (fun t => shift p t v) (𝓝 x) (𝓝 (shift p x v)))
    (e.isClosed_setOfPred_tendsto (shift p x).continuous) ?_ ?_ ?_ ?_ σ
  · intro u
    simp_rw [shift_point]
    have c := point_jet_cont (show i ≤ m+1 by omega)
    exact ((c.comp (continuous_id.add continuous_const)).sub c).tendsto x
  · simp only [map_zero]; exact tendsto_const_nhds
  · intro u v a b
    simp only [map_add]
    exact a.add b
  · intro t u a
    simp only [map_smul]
    exact a.const_smul t

lemma shift_integral (p : n+i ≤ m) (q : n+(i+1) ≤ m) (a b : ℝ) (σ : Law n) :
    (∫ t in a..b, shift q t σ) = shift p b σ - shift p a σ := by
  have c : Continuous (fun v => ∫ t in a..b, shift q t v) := by
    apply LipschitzWith.continuous (K := ⟨|b-a|,abs_nonneg _⟩)
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    rw [dist_eq_norm,dist_eq_norm,← intervalIntegral.integral_sub
      ((shift_cont q u).intervalIntegrable _ _) ((shift_cont q v).intervalIntegrable _ _),
      mul_comm]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => by
      rw [← map_sub]; exact shift_norm q t _
  refine point_induction (fun v => (∫ t in a..b, shift q t v) = shift p b v - shift p a v)
    (isClosed_eq c ((shift p b).continuous.sub (shift p a).continuous)) ?_ ?_ ?_ ?_ σ
  · intro x
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _
      ((shift_cont q (point n x)).intervalIntegrable _ _)
    intro t _
    simp_rw [shift_point]
    have h (z : ℝ) := (point_deriv (show i ≤ m by omega) z).1
    simpa only [Function.comp_def,Pi.sub_def,one_smul] using
      (((h (t+x)).scomp t ((hasDerivAt_id' t).add_const x)).sub (h t))
  · simp
  · intro u v h l
    simp only [map_add]
    rw [intervalIntegral.integral_add ((shift_cont q u).intervalIntegrable _ _)
      ((shift_cont q v).intervalIntegrable _ _),h,l]
    abel
  · intro r u h
    simp only [map_smul,intervalIntegral.integral_smul,h,smul_sub]

theorem shift_deriv (p : n+i ≤ m) (q : n+(i+1) ≤ m) (x : ℝ) (σ : Law n) :
    HasDerivAt (fun t => shift p t σ) (shift q x σ) x := by
  have c := shift_cont q σ
  have d := intervalIntegral.integral_hasDerivAt_right (a := (0:ℝ)) (b := x)
    (c.intervalIntegrable _ _) c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  have e (y : ℝ) : (∫ t in (0:ℝ)..y, shift q t σ) + shift p 0 σ = shift p y σ := by
    rw [shift_integral p q,sub_add_cancel]
  simpa only [e] using d.add_const (shift p 0 σ)

end SparseLaw.Slope.LogInsert.Weak
