module

public import SparseLaw.Slope.SmoothTests

@[expose] public section


/-! # Positive integer powers of the signed insertion coefficient -/
open MeasureTheory Set Filter Topology Real
noncomputable section
namespace SparseLaw.Slope.LogInsert.Branch
open SmoothBound
variable {Ω : Type} [MeasurableSpace Ω] (P : Branch Ω)

def power (j : ℕ) (u : ℝ) (z : Ω) := P.c u z ^ j
def dPower (j : ℕ) (u : ℝ) (z : Ω) := _root_.deriv (fun v => P.power j v z) u
def act (w : ℝ → Ω → ℝ) (f : ℝ → ℝ) (u : ℝ) :=
  ∫ z, w u z*f (P.next u z) ∂P.law
def T (j : ℕ) := P.act (P.power j)
def lowerTerm (j : ℕ) := P.act (P.dPower j)

lemma T_one (f : Test) : P.T 1 f = P.L f := by
  funext u
  simp [T,act,L,term,power]

lemma mpower (j : ℕ) (u : ℝ) : Measurable (P.power j u) := (P.mc u).pow_const _

lemma power_int (j : ℕ) (f : Test) (u : ℝ) :
    Integrable (fun z => P.power j u z*f (P.next u z)) P.law := by
  refine .of_bound ((P.mpower _ _).mul
    (f.continuous.measurable.comp (P.mn u))).aestronglyMeasurable ‖f‖ ?_
  filter_upwards [P.regular] with z h
  rw [Real.norm_eq_abs,abs_mul,power,abs_pow]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (h.2 u).2.2.1)).trans
    (f.norm_coe_le_norm _)

def actionCost (n : ℕ) (B D : ℝ) := 2^n * B * compCost B n * D

lemma actionCost_nn {B D : ℝ} (n : ℕ) (b : 0 ≤ B) (d : 0 ≤ D) :
    0 ≤ actionCost n B D := by
  unfold actionCost
  have := comp_nonneg b n
  positivity

variable {P} {f : ℝ → ℝ} {n j : ℕ} {B D M : ℝ}

lemma Powers.action (h : P.Powers n B) (d : P.mass ≤ D) (l : SmoothBound n f M)
    {w : ℝ → Ω → ℝ} (m : ∀ u, AEStronglyMeasurable (w u) P.law)
    (s : ∀ᵐ z ∂P.law, SmoothBound n (fun u => w u z) B) :
    SmoothBound n (P.act w f) (actionCost n B D * M) := by
  have a := h.pos
  have b := l.nn
  have y := comp_nonneg a n
  have i (u : ℝ) : AEStronglyMeasurable (fun z => w u z * f (P.next u z)) P.law :=
    (m u).mul (l.smooth.continuous.measurable.comp (P.mn u)).aestronglyMeasurable
  have t : ∀ᵐ z ∂P.law,
      SmoothBound n (fun u => w u z*f (P.next u z)) (2^n*B*(compCost B n*M)) := by
    filter_upwards [s,h.coeff,P.regular] with z r c v
    exact r.mul (l.compose (g := fun u => P.next u z) (fun u => (v.2 u).1) c)
  refine (SmoothBound.mean i t).mono ?_
  exact (mul_le_mul_of_nonneg_left d (by positivity :
    0 ≤ 2^n*B*(compCost B n*M))).trans_eq (by unfold actionCost; ring)

lemma Powers.leading (h : P.Powers n B) (d : P.mass ≤ D) (p : 1 ≤ j) (l : SmoothBound n f M) :
    SmoothBound n (P.T j f) (actionCost n B D * M) :=
  h.action d l (fun u => (P.mpower j u).aestronglyMeasurable) (h.jets j p)

lemma Powers.md (h : P.Powers (n+1) B) (p : 1 ≤ j) (u : ℝ) :
    AEStronglyMeasurable (P.dPower j u) P.law :=
  measurable_prime (f := P.power j) (fun v => (P.mpower j v).aestronglyMeasurable) (h.jets j p) u

lemma Powers.remainder (h : P.Powers (n+1) B) (d : P.mass ≤ D)
    (p : 1 ≤ j) (l : SmoothBound n f M) :
    SmoothBound n (P.lowerTerm j f) (actionCost n B D * M) :=
  h.lower.action d l (h.md p) ((h.jets j p).mono fun _ h => h.prime)

end SparseLaw.Slope.LogInsert.Branch
