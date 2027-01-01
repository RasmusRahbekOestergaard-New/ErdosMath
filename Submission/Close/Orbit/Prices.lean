import Submission.Close.Orbit.Local

/-! The negative change of measure multiplies the moment frequencies
by a common product of site counts. The positive tilt compensates for
measuring the gap on the old side. All operations here are integral. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
namespace Close.Orbit
open Close.Physical Close.Physical.Nine Finset
open Shape

def numerator (same pos : Bool) : Shape → ℕ :=
  if same then
    if pos then family 17 41 49 41
    else family 5 11 5 11
  else
    if pos then family 15649351856675 37900700746807 625546232924 4299265293116
    else family 9650511031740712606615 13039832889210902114064893 60891502173946586320981 99480313031419846130535

def denominator (same pos : Bool) : Shape → ℕ :=
  if same then
    if pos then family 9 9 9 9
    else family 9 36 18 36
  else
    if pos then family 1827752721309 7311010885236 203083635701 1827752721309
    else family 24403169168889971563764 46242671149578060415819872 323706798356635927921056 659679288578618882173952

def tilt (p : Bool) : Shape → ℕ :=
  if p then family 2 8 32 64
  else family 2171870750823880666794596886450600110495520 1286001469415615493368431994944051801450620 787269799699259216866871664309324593025060 621740103106449933583327003766611163143248

def scale (p : Bool) : ℕ := if p then 1 else 64
def value (p : Bool) (j : ℕ) : ℕ := if p then 2^j else 64/2^j

theorem den_pos (w p : Bool) (s : Shape) : 0 < denominator w p s := by
  revert w p s
  decide +kernel

theorem num_pos (w p : Bool) (s : Shape) : 0 < numerator w p s := by
  revert w p s
  decide +kernel

theorem tilt_pos (p : Bool) (s : Shape) : 0 < tilt p s := by
  revert p s
  decide +kernel

theorem same_sum (p : Bool) (i : Kind) :
    (∑ r, value p (dist i i r)) * denominator true p (kind i) =
      9 * scale p * numerator true p (kind i) := by
  revert p i
  decide +kernel

abbrev Comparison (i : Kind) :=
  ∀ p : Bool, (∑ j, ∑ r, per j * value p (dist i j r) * tilt p (kind j)) *
    denominator false p (kind i) =
    units * scale p * numerator false p (kind i) * tilt p (kind i)

end Close.Orbit
