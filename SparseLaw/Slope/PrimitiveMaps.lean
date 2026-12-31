module

public import SparseLaw.Slope.PrimitiveSpace

@[expose] public section


/-! # Transport on the completion

Continuous linear identities on the ambient sample space pass from
the point differences to their closed linear span. This gives both
the change of index and the tests for the adjoint equation.
-/
open MeasureTheory Set Real
open scoped BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert.Weak
variable {n m : ℕ}

theorem agree {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F G : Samples n →L[ℝ] E) (h : ∀ u, F (sample n u) = G (sample n u))
    (σ : Law n) : F σ.val = G σ.val := by
  apply ContinuousLinearMap.eqOn_closure_span (f := F) (g := G) (s := range (sample n))
    _ (show σ.val ∈ closure (Submodule.span ℝ (range (sample n)) : Set (Samples n))
      from σ.property)
  rintro _ ⟨u,rfl⟩
  exact h u

def lift (F : Samples n →L[ℝ] Samples m) (h : ∀ u, F (sample n u) ∈ space m) :
    Law n →L[ℝ] Law m := by
  have t : space n ≤ (space m).comap F.toLinearMap := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨u,rfl⟩
      exact h u
    exact (closed m).preimage F.continuous
  exact F.restrict (fun _ v => t v)

def reindex (f : UnitTest m → UnitTest n) : Samples n →L[ℝ] Samples m :=
  BoundedContinuousFunction.compContinuousCLM ℝ ℝ ⟨f,continuous_of_discreteTopology⟩

def restrict (p : n ≤ m) (f : UnitTest m) : UnitTest n :=
  ⟨f.k,f.unit.restrict (Nat.succ_le_succ p)⟩

def weaken (p : n ≤ m) : Law n →L[ℝ] Law m :=
  lift (reindex (restrict p)) fun u => (point m u).property

lemma weaken_point (p : n ≤ m) (u : ℝ) : weaken p (point n u) = point m u := rfl

lemma weaken_norm (p : n ≤ m) (σ : Law n) : ‖weaken p σ‖ ≤ ‖σ‖ :=
  norm_le (norm_nonneg _) fun f => eval_norm (restrict p f) σ

lemma weaken_centre (p : n ≤ m) {μ : Measure ℝ} (h : Integrable (fun x => x) μ) :
    weaken p (centre n μ) = centre m μ :=
  ((weaken p).integral_comp_comm (point_int n h)).symm

def scale {C : ℝ} (c : 0 < C) {k : C1} (h : SmoothBound (n+1) k.val C) : UnitTest n :=
  ⟨C⁻¹ • k,(h.scale C⁻¹).mono (by rw [abs_of_pos (inv_pos.mpr c),inv_mul_cancel₀ c.ne'])⟩

lemma unscale {C : ℝ} (c : 0 < C) {k : C1} (h : SmoothBound (n+1) k.val C) (u : ℝ) :
    C * anti (scale c h).k.val u = anti k.val u := by
  change C * (∫ t in (0:ℝ)..u, C⁻¹ * k.val t) = _
  rw [intervalIntegral.integral_const_mul,← mul_assoc,mul_inv_cancel₀ c.ne',one_mul]
  rfl

end SparseLaw.Slope.LogInsert.Weak
