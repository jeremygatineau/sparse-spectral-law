module

public import SparseLaw.Slope.BranchLoss

@[expose] public section


/-! # Harmonic comparison for the shortened kernel

Work with the ratio to H and clear the positive denominator in the
transition inequalities. The drift denominator is then W.
-/
open MeasureTheory Set Filter Topology Real
open scoped BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert.Branch
variable {Ω : Type} [MeasurableSpace Ω] (P : Branch Ω)

lemma K_add (H W : Test) (a b u : ℝ) :
    P.K (a • H + b • W : Test) u = a * P.K H u + b * P.K W u := by
  unfold K
  rw [← integral_const_mul,← integral_const_mul,← integral_add
    ((P.K_int H u).const_mul a) ((P.K_int W u).const_mul b)]
  exact integral_congr_ae (.of_forall fun z => by simp [mul_add,mul_left_comm])

lemma dominated (f w : Test) (h : ∀ v, |f v| ≤ w v) (u : ℝ) : |P.L f u| ≤ P.K w u := by
  simpa using P.value_le f w (R := 1) (by simpa using h) u

theorem maximum (D : P.Drift) (F : P.Harmonic) {γ : ℝ} (g : γ ∈ Icc (0:ℝ) 1)
    (k : Test) (eq : ∀ u, k u = γ * P.L k u) :
    ∃ x, ∀ u, |k u / F.H u| ≤ |k x / F.H x| := by
  have h : Continuous (fun u => |k u / F.H u|) :=
    (k.continuous.div F.H.continuous (fun u => (F.pos u).ne')).abs
  obtain ⟨x,hx,m⟩ := D.compact.exists_isMaxOn D.ne h.continuousOn
  let M := |k x / F.H x|
  have mp : 0 ≤ M := abs_nonneg _
  let r (u : ℝ) := (|k u| - M*F.H u) / D.W u
  let R := sSup (range r)
  have wp u := one_pos.trans_le (D.lo u)
  have b : BddAbove (range r) := by
    refine ⟨‖k‖,forall_mem_range.mpr fun u => ?_⟩
    unfold r
    rw [div_le_iff₀ (wp u)]
    exact (sub_le_self _ (mul_nonneg mp (F.pos _).le)).trans
      ((k.norm_coe_le_norm _).trans (le_mul_of_one_le_right (norm_nonneg _) (D.lo _)))
  have l (u : ℝ) : |k u| ≤ M*F.H u + R*D.W u := by
    have e : r u ≤ R := le_csSup b (mem_range_self _)
    unfold r at e
    rw [div_le_iff₀ (wp u)] at e
    linarith only [e]
  refine ⟨x,fun u => ?_⟩
  change _ ≤ M
  rw [abs_div,abs_of_pos (F.pos _),div_le_iff₀ (F.pos _)]
  by_contra! fail
  have p : 0 < R := (div_pos (sub_pos.mpr fail) (wp _)).trans_le
    (le_csSup b (mem_range_self u))
  let θ := min (D.δ / ‖D.W‖) 1
  have wh := (wp 0).trans_le ((le_abs_self _).trans (D.W.norm_coe_le_norm _))
  have tp : 0 < θ := lt_min (div_pos D.pos wh) one_pos
  apply (sub_lt_self R (mul_pos p tp)).not_ge
  refine csSup_le (range_nonempty r) (forall_mem_range.mpr fun v => ?_)
  unfold r
  rw [div_le_iff₀ (wp v)]
  by_cases i : v ∈ D.I
  · have j : |k v / F.H v| ≤ M := m i
    rw [abs_div,abs_of_pos (F.pos _),div_le_iff₀ (F.pos _)] at j
    exact (sub_nonpos.mpr j).trans (mul_nonneg (sub_nonneg.mpr
      (mul_le_of_le_one_right p.le (min_le_right _ _))) (wp _).le)
  have j : |P.L k v| ≤ M*F.H v + R*P.K D.W v := by
    have a := P.dominated k (M • F.H + R • D.W) l v
    rwa [P.K_add,F.eq] at a
  have d : θ*D.W v ≤ D.δ := by
    refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (D.W.norm_coe_le_norm v)) tp.le).trans ?_
    exact (le_div_iff₀ wh).mp (min_le_left _ _)
  have t : |k v| ≤ |P.L k v| := by
    rw [eq v,abs_mul,abs_of_nonneg g.1]
    exact mul_le_of_le_one_left (abs_nonneg _) g.2
  linarith only [t,j,mul_le_mul_of_nonneg_left (D.loss v i) p.le,mul_le_mul_of_nonneg_left d p.le]

end SparseLaw.Slope.LogInsert.Branch
