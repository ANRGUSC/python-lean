-- Generated from arithmetic.py (SHA256 659c38b7833fb13365b9be74bf23776ec635c348a6c58ffd51277f055d8f2f8f)
import PyLean.Core

namespace PyLean.Pure

/-- `checked.finish`, translated from Python. -/
def finish (start : Int) (duration : Int) : Int := Id.run do
  return (start + duration)

def finishSource : Expr := (.add (.arg 0) (.arg 1))
theorem finish_preserves (start duration : Int) :
    finishSource.eval [start, duration] = finish start duration := by rfl

/-- `checked.slack`, translated from Python. -/
def slack (deadline : Int) (start : Int) (duration : Int) : Int := Id.run do
  return (deadline - (start + duration))

def slackSource : Expr := (.sub (.arg 0) (.add (.arg 1) (.arg 2)))
theorem slack_preserves (deadline start duration : Int) :
    slackSource.eval [deadline, start, duration] = slack deadline start duration := by rfl

/-- `checked.square_distance`, translated from Python. -/
def square_distance (x : Int) (y : Int) : Int := Id.run do
  return ((x - y) * (x - y))

def square_distanceSource : Expr := (.mul (.sub (.arg 0) (.arg 1)) (.sub (.arg 0) (.arg 1)))
theorem square_distance_preserves (x y : Int) :
    square_distanceSource.eval [x, y] = square_distance x y := by rfl

end PyLean.Pure
