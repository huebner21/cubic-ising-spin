import StrictIsing.Reduction

/-! A finitely supported signed linear combination of lattice spins and a mirror. -/
noncomputable section
namespace StrictIsing.Cubic
open scoped symmDiff Classical

structure Probe where
  U : Finset Site
  w : Site → ℝ
  mirror : Site → Site

def Probe.single (p : Probe) (K : ℝ) :=
  ∑ x ∈ p.U, ∑ y ∈ p.U, p.w x * p.w y * pair K x (p.mirror y)

def Probe.mixed (p : Probe) (K : ℝ) (b c d : Site) :=
  ∑ x ∈ p.U, p.w x * moment K (marks x b c d)

def tripleMarks (b c d : Site) : Finset Site := ({b} ∆ {c}) ∆ {d}

def Probe.triple (p : Probe) (K : ℝ) (b c d : Site) :=
  moment K (tripleMarks b c d ∆ tripleMarks (p.mirror b) (p.mirror c) (p.mirror d))

def Probe.linear (p : Probe) (K : ℝ) (b : Site) :=
  ∑ x ∈ p.U, p.w x * pair K x b

def Probe.sum (p : Probe) (f : Site → ℝ) := ∑ x ∈ p.U, p.w x * f x

end StrictIsing.Cubic
