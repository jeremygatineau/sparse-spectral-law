module

public import SparseLaw.Slope.ConditionalJetActual

@[expose] public section


/-! # Width change and transfer to the critical degree at fixed nodes -/
open Set Filter Topology
open scoped NNReal
noncomputable section
namespace SparseLaw.Slightly.ConditionalJet
open Slope.Survival.Corner Slope.Survival.Corner.Trial Parameters

lemma rescale.enlarge {U V : ℝ} {r : ℕ} {W : Set ℝ} {g : ℝ → ℝ} (h : BddSlopes U r W g)
    (p : U ≤ V) : BddSlopes V r W g := by
  induction r generalizing W g with
  | zero => exact fun x hx => (h.bound _ hx).trans p
  | succ r ih => exact ⟨fun x hx => (h.bound _ hx).trans p,fun x hx => ih (h.2 _ hx)⟩

lemma rescale {a b C D : ℝ} {f : ℝ → ℝ} {s t : Set ℝ} {k : ℕ}
    (p : 0 ≤ C) (d : 1 ≤ D) (A : 0 ≤ a) (B : 0 < b) (l : b ≤ D)
    (v : MapsTo (fun x => b*x) s t) (h : BddSlopes C k t f) :
    BddSlopes (a*D^k*C) k s (fun x => a*f (b*x)) := by
  induction k generalizing a f s t with
  | zero =>
    intro x hx
    rw [pow_zero,mul_one,abs_mul,abs_of_nonneg A]
    exact mul_le_mul_of_nonneg_left (h.bound _ (v hx)) A
  | succ k ih =>
    refine ⟨fun x hx => ?_,fun x hx => ?_⟩
    · rw [abs_mul,abs_of_nonneg A]
      exact mul_le_mul (le_mul_of_one_le_right A (one_le_pow₀ d)) (h.bound _ (v hx))
        (abs_nonneg _) (mul_nonneg A (zero_le_one.trans (one_le_pow₀ d)))
    have m : MapsTo (fun z => b*z) (s \ {x}) (t \ {b*x}) := by
      intro z hz
      exact ⟨v hz.1,fun e => hz.2 (mul_left_cancel₀ B.ne' e)⟩
    have w := ih (mul_nonneg A B.le) m (h.2 _ (v hx))
    have q : a*b*D^k*C ≤ a*D^(k+1)*C := by
      rw [pow_succ',← mul_assoc a]
      gcongr
    have g : BddSlopes (a*b*D^k*C) k (s \ {x}) (_root_.slope (fun u => a*f (b*u)) x) := by
      apply w.congr
      intro y hy
      have e := sub_ne_zero.mpr hy.2
      simp only [slope_def_field,← mul_sub]
      field_simp
    exact rescale.enlarge g q

lemma slopes_limit {C : ℝ} {s : Set ℝ} {k : ℕ} {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (h : ∀ᶠ d in 𝓝[>] (1:ℝ), BddSlopes C k s (f d))
    (t : ∀ x ∈ s, Tendsto (fun d => f d x) (𝓝[>] (1:ℝ)) (𝓝 (g x))) :
    BddSlopes C k s g := by
  induction k generalizing s f g with
  | zero => exact fun x hx => le_of_tendsto (t x hx).abs (h.mono fun _ a => a.bound _ hx)
  | succ k ih =>
    refine ⟨fun x hx => le_of_tendsto (t x hx).abs (h.mono fun _ a => a.bound _ hx),
      fun x hx => ih (f := fun d => _root_.slope (f d) x) (h.mono fun _ a => a.2 _ hx) ?_⟩
    intro y hy
    simp only [slope_def_field]
    exact ((t y hy.1).sub (t x hx)).div_const _

def radialFactor (P : Parameters) := P.mass/(P.d-1)^2
def widthFactor (P : Parameters) := (P.d-1)/P.s

lemma radialFactor_bound (P : Parameters) : radialFactor P ≤ 8 := by
  have u := sub_pos.mpr P.hd
  have v := P.hs
  have l := (Agenda.root_bounds (ε := P.d-1) v (by simpa using P.eq)).2
  have b : 1-P.r ≤ 2*P.s := calc
    1-P.r ≤ 1-(1-P.s)^2 :=
      sub_le_sub_left (le_mul_of_one_le_left (sq_nonneg _) P.hd.le) _
    _ ≤ 2*P.s := by nlinarith only [sq_nonneg P.s]
  rw [radialFactor,div_le_iff₀ (sq_pos_of_pos u)]
  calc
    P.mass ≤ P.s*(2*P.s) := mul_le_mul_of_nonneg_left b v.le
    _ ≤ (2*(P.d-1))*(2*(2*(P.d-1))) := by gcongr
    _ = _ := by ring

lemma factors {D : ℝ} (P : Parameters) (h : P.d ≤ D) :
    0 < radialFactor P ∧ radialFactor P ≤ 8*D ∧ 0 < widthFactor P ∧ widthFactor P ≤ D := by
  have u := sub_pos.mpr P.hd
  have v := P.hs
  have k := (extinction_margin P.hd v P.eq).1
  refine ⟨div_pos P.mp (sq_pos_of_pos u),
    (radialFactor_bound P).trans (le_mul_of_one_le_right (by norm_num) (P.hd.le.trans h)),
    div_pos u v,?_⟩
  rw [widthFactor,div_le_iff₀ v]
  linarith only [k,mul_le_mul_of_nonneg_right h v.le]

end SparseLaw.Slightly.ConditionalJet
