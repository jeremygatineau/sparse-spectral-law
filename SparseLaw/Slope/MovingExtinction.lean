module

public import SparseLaw.Slope.MovingLimit
public import SparseLaw.Flow.ContinuousExtinct
public import SparseLaw.Tree.Extinction
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Tracking extinction as the degree varies

The finite-depth extinction probabilities are continuous by the Poisson
generating function. Their limit stays on the smaller branch of the
fixed equation by dχ < 1. The truncated tree bound has a mean that is
independent of d, so no common probability space is needed.
-/
open MeasureTheory Filter Topology Set Real
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.Survival
open PoissonLaw Stationary Stationary.Tree AmplitudeEdge
variable {d : ℝ≥0} {D : ℕ → ℝ≥0} {l : ℝ}

lemma chi_spec (hd : 1 < (d:ℝ)) :
    chi d ∈ Ioo (0:ℝ) 1 ∧ chi d = exp (d*(chi d-1)) ∧ d*chi d < 1 := by
  have h := (amplitude_limit hd).extinction_probability (zero_lt_one.trans hd)
  have p : chi d < 1 := h.2.1
  have j : chi d = exp (d*(chi d-1)) := h.2.2.1
  have k : 1-chi d = 1-exp (-(d*(1-chi d))) := by
    rw [show -(d*(1-chi d)) = d*(chi d-1) by ring,← j]
  exact ⟨⟨h.1,p⟩,j,by simpa using (Slightly.extinction_margin hd (sub_pos.mpr p) k).1⟩

lemma chi_limit (hd : 1 < (d:ℝ)) (hD : ∀ n, 1 < (D n:ℝ))
    (L : Tendsto (fun n => (D n:ℝ)) atTop (𝓝 d)) :
    Tendsto (fun n => chi (D n)) atTop (𝓝 (chi d)) := by
  intro W w
  change ∀ᶠ n in atTop, chi (D n) ∈ W
  by_contra! bad
  obtain ⟨ψ,p,m⟩ := extraction_of_frequently_atTop bad
  obtain ⟨y,g,φ,h,H⟩ := isCompact_Icc.tendsto_subseq
    (fun n => (show chi (D (ψ n)) ∈ Icc (0:ℝ) 1 from Ioo_subset_Icc_self (chi_spec (hD _)).1))
  have V := (L.comp p.tendsto_atTop).comp h.tendsto_atTop
  have i : (d:ℝ)*y ≤ 1 := le_of_tendsto' (V.mul H) fun n => (chi_spec (hD _)).2.2.le
  have j : y = exp (d*(y-1)) := tendsto_nhds_unique
    (H.congr fun n => (chi_spec (hD _)).2.1) (V.mul (H.sub_const 1)).rexp
  have e : y = chi d := (amplitude_limit hd).extinction_probability (zero_lt_one.trans hd)
    |>.2.2.2 _ (by nlinarith) j
  rw [e] at H
  obtain ⟨n,x⟩ := (H.eventually w).exists
  exact m _ x

def empty (d : ℝ≥0) (n : ℕ) := {w | normalizedGeneration d n w = 0}
lemma m_empty (d : ℝ≥0) (n : ℕ) : MeasurableSet (empty d n) :=
  measurable_G d n (measurableSet_singleton 0)

lemma empty_limit (hd : 1 < (d:ℝ)) (hD : ∀ n, 1 < (D n:ℝ))
    (L : Tendsto (fun n => (D n:ℝ)) atTop (𝓝 d)) (k : ℕ) :
    Tendsto (fun n => (poisson (D n)).real (empty (D n) k)) atTop
      (𝓝 ((poisson d).real (empty d k))) := by
  induction k with
  | zero =>
    have z (d : ℝ≥0) : empty d 0 = ∅ := by ext; simp [empty,normalizedGeneration,LogRatio.Tree.gen]
    simp [z]
  | succ k ih =>
    have e {d : ℝ≥0} (j : 1 < (d:ℝ)) : (poisson d).real (empty d (k+1)) =
        exp (d*((poisson d).real (empty d k)-1)) := by
      unfold empty
      rw [nextG]
      exact zero_side (zero_lt_one.trans j) (measurable_G d k)
        (.of_forall (offspring.gen_nonneg (zero_lt_one.trans j) k))
    rw [e hd]
    exact (L.mul (ih.sub_const 1)).rexp.congr fun n => (e (hD n)).symm

def pref (l : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => (1+pref l n)/l

lemma prefix_mean (hd : 0 < (d:ℝ)) (hl : 0 < l) (k : ℕ) :
    Integrable (Flow.prefixBound d l k) (poisson d) ∧
    (∀ᵐ w ∂poisson d, 0 ≤ Flow.prefixBound d l k w) ∧
    (∫ w, Flow.prefixBound d l k w ∂poisson d) = pref l k := by
  induction k with
  | zero => simp [Flow.prefixBound,pref]
  | succ k ih =>
    have e : Flow.prefixBound d l (k+1) =
        fun w => (1+side d true (Flow.prefixBound d l k) w)/l := by
      ext w
      simp only [Flow.prefixBound,branchInput_side]
    have j := integrable_side (b := true) hd (Flow.prefix_meas _) ih.1
    rw [e]
    refine ⟨((integrable_const _).add j).div_const _,?_,?_⟩
    · filter_upwards [side_nonneg (b := true) ih.2.1] with w h
      exact div_nonneg (add_nonneg zero_le_one h) hl.le
    rw [integral_div,integral_add (integrable_const _) j,integral_const,probReal_univ,one_smul,
      integral_side hd (Flow.prefix_meas _) ih.1,ih.2.2,pref]

end SparseLaw.Slope.Survival
