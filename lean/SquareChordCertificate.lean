import Mathlib

/-!
# Rational lower certificate for the square-chord intersection density

All input numbers are integers in fixed units. The four real angular
densities and the box bounds are derived in square-chords.txt. The evaluator
below rechecks those lower bounds on a dyadic cover, independently of Python.
Credit: @seionwon.
-/

namespace SquareChordCertificate

def unit : ℤ := 2^30

structure Box where
  x0 : ℤ
  x1 : ℤ
  y0 : ℤ
  y1 : ℤ
  deriving Repr

/-- Increasing positive slope bins, including the small initial interval. -/
def bins : List (ℤ × ℤ) :=
  let tiny := unit / 2^18
  (0,tiny) :: (List.range 18).flatMap (fun k =>
    let low := tiny * 2^k
    (List.range 16).map (fun i =>
      (low + (i:ℤ)*low/16,low + ((i:ℤ)+1)*low/16)))

/-- Lower angular mass, rounded down. Impossible cases receive a sentinel
larger than any candidate numerator on the unit square. -/
def mass (B : Box) (a b : ℤ) : ℤ :=
  let amin := B.y0*unit-b*B.x1
  let amax := B.y1*unit-a*B.x0
  let bmin := B.y0*unit+a*(unit-B.x1)
  let bmax := B.y1*unit+b*(unit-B.x0)
  let top := 3*unit^2
  let lr := if amax≥0 ∧ bmin≤unit^2 then b^2 else top
  let br := if amin≤0 ∧ bmin≤unit^2 then bmin else top
  let lt' := if amax≥0 ∧ bmax≥unit^2 then unit^2-amax else top
  (b-a)*min lr (min br lt') / b^2

structure Angular where
  massSum : ℤ
  moment : ℤ
  difference : ℤ
  deriving Repr

def Angular.addBin (p : Angular) (s m : ℤ) : Angular :=
  ⟨p.massSum+m,p.moment+s*m,p.difference+m*(s*p.massSum-p.moment)⟩

def stats (B : Box) : Angular :=
  let reflect : Box := ⟨unit-B.x1,unit-B.x0,B.y0,B.y1⟩
  let left := bins.reverse.foldl (fun p t => p.addBin (-(t.1+t.2)) (mass reflect t.1 t.2))
    (⟨0,0,0⟩:Angular)
  bins.foldl (fun p t => p.addBin (t.1+t.2) (mass B t.1 t.2)) left

def meetsBound (B : Box) : Bool :=
  let H := stats B
  let V := stats ⟨B.y0,B.y1,B.x0,B.x1⟩
  let num := 2*unit*(H.difference+V.difference)+4*unit^2*H.massSum*V.massSum-H.moment*V.moment
  decide (12*num≥61*(4*unit^4))

def children (B : Box) : List Box :=
  let u := (B.x0+B.x1)/2
  let v := (B.y0+B.y1)/2
  [⟨B.x0,u,B.y0,v⟩,⟨u,B.x1,B.y0,v⟩,⟨B.x0,u,v,B.y1⟩,⟨u,B.x1,v,B.y1⟩]

def certified : ℕ → Box → Bool
  | 0,B => B.y1≤B.x0 || max B.x1 B.y1≤unit/32 || meetsBound B
  | fuel+1,B =>
    B.y1≤B.x0 || max B.x1 B.y1≤unit/32 || meetsBound B ||
      (children B).all (certified fuel)

#eval certified 8 ⟨0,unit/2,0,unit/2⟩

end SquareChordCertificate
