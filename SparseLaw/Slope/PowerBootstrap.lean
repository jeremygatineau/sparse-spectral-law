module

public import SparseLaw.Slope.PowerInverse

@[expose] public section


/-! # The signed inverse in every bounded derivative norm

At a fixed order all estimates below are uniform in j ≥ 1 and
0 ≤ γ ≤ 1. Only the first power needs the signed comparison.
-/
open MeasureTheory Set Filter Topology Real
noncomputable section
namespace SparseLaw.Slope.LogInsert.Branch
open Powers
variable {Ω : Type} [MeasurableSpace Ω] {P : Branch Ω}
  {B D E M l δ γ : ℝ} {w : Test} {j n : ℕ}

theorem bootstrap (m : P.Margin w l δ) (d : P.mass ≤ D) (e : 0 < E) (c : P.Controlled E)
    (h : P.Powers (n+1) B) (p : 1 ≤ j) (g : γ ∈ Icc (0:ℝ) 1)
    {f : C1} {y : ℝ → ℝ} (a : SmoothBound (n+1) y M) (s : P.Solves j γ f.val y) :
    SmoothBound (n+1) f.val (cost w δ B D E n * M) := by
  refine Couple.bootstrap (f := fun _ => f) (y := fun _ => y) m.solo e (h.solo d) p g (fun _ => a) (Solves.solo s) (fun i => ?_) true
  subst i
  have z : SmoothBound (0+1) y M := a.restrict (by omega)
  have v : P.system γ f = z.toC1 := C1.ext fun u => by rw [system_val,← T_one]; exact s u
  exact ((pi_norm_const f).le.trans ((c γ g).2 f)).trans (mul_le_mul_of_nonneg_left (v ▸ z.norm) e.le)

theorem smooth_inverse (m : P.Margin w l δ) (d : P.mass ≤ D) (e : 0 < E) (c : P.Controlled E)
    (h : P.Powers (n+1) B) (g : γ ∈ Icc (0:ℝ) 1) {y : ℝ → ℝ}
    (a : SmoothBound (n+1) y M) :
    (∃! f : C1, P.system γ f = a.toC1) ∧
    ∀ f : C1, P.system γ f = a.toC1 →
      SmoothBound (n+1) f.val (cost w δ B D E n * M) := by
  obtain ⟨f,j⟩ := (c γ g).1.2 a.toC1
  refine ⟨⟨f,j,fun k t => (c γ g).1.1 (t.trans j.symm)⟩,fun k t => ?_⟩
  apply bootstrap m d e c h (j := 1) le_rfl g a
  intro u
  rw [T_one,← system_val,t]
  rfl

end SparseLaw.Slope.LogInsert.Branch
