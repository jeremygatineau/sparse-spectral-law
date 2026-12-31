module

public import SparseLaw.MessageLaw.Base

@[expose] public section


/-! # Two root stars sharing their outgoing environments

Skip the incoming child on the second star. For the price comparison
we use the event on which the skipped vertex has one incoming edge
and no outgoing edges. Without this conditioning, each star has the
ordinary law. -/

noncomputable section
namespace SparseLaw.Slope.Stars
open Flow Stationary.Tree
open scoped NNReal

def child (e : Env) : Env := (unpack e).2.2 0
def skipIn (w : Star) : Star := (w.1, w.2.1, fun i => child (w.2.2 i))

def good (d : ℝ≥0) (q t v h R : ℝ) : Set Env :=
  {e | stationary d q v e ∈ Set.Icc h R ∧ stationary d t v e ∈ Set.Icc 0 R}

def single (G : Set Env) : Set Env :=
  {e | (unpack e).1.1 = 0 ∧ (unpack e).2.1 = 1 ∧ child e ∈ G}

def event (G : Set Env) : Set Star := twice (single G ×ˢ G)

def incoming (d v x : ℝ) := v+x/d
def extended (d p v x : ℝ) := v+incoming d v x/(d*(p+v*incoming d v x))

def row (d p v b y z : ℝ) : Tri :=
  let den := p+(v+(y+z)/d)*b
  (p/den, b*y/(d*den))

def shortRow (d p v x y z : ℝ) := row d p v (incoming d v x) y z
def longRow (d p v x y z : ℝ) := row d p v (extended d p v x) y z

def priceCost (d p t v x y z X Y Z : ℝ) :=
  triCost (shortRow d p v x y z) (shortRow d t v X Y Z) +
  triCost (longRow d p v x y z) (longRow d t v X Y Z)

end SparseLaw.Slope.Stars
