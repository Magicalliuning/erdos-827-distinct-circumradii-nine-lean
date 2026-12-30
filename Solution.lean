module

public import Erdos827DistinctCircumradiiNine
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

@[expose] public section

namespace Erdos827

theorem erdos_827.variants.n_four_le : n 4 ≤ 9 :=
  Erdos827DistinctCircumradiiNine.main

end Erdos827
