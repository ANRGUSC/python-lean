-- Generated with python -m pythonlean.textcert
import PyLean.TextParse

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
namespace PyLean.Text

-- SHA256 072227c8b564da4f09309e38d32a831d9a691e8a16e55c4895a9527f451d5161
def finishSrc : String := "def finish(start: int, duration: int) -> int:\n    return start + duration"
def finishDef : Definition :=
  ⟨"finish", ["start", "duration"], (.binary .plus (.name "start") (.name "duration"))⟩
theorem finish_parse : parse finishSrc = some finishDef := by rfl
theorem finish_checked (args : List Int) :
    (semantics finishSrc args).map embed = some (executable finishDef args) :=
  accepted _ _ finish_parse args

-- SHA256 804067cdff47f2de99d0fe02274fe13384842faa7bdbdfa8e907271da9289902
def slackSrc : String := "def slack(deadline: int, start: int, duration: int) -> int:\n    return deadline - (start + duration)"
def slackDef : Definition :=
  ⟨"slack", ["deadline", "start", "duration"], (.binary .minus (.name "deadline") (.binary .plus (.name "start") (.name "duration")))⟩
theorem slack_parse : parse slackSrc = some slackDef := by rfl
theorem slack_checked (args : List Int) :
    (semantics slackSrc args).map embed = some (executable slackDef args) :=
  accepted _ _ slack_parse args

-- SHA256 0e833201dffd7f5ad380e0594e7460a2d00fb3bb511d6eb0ce0002f595a89df6
def square_distanceSrc : String := "def square_distance(x: int, y: int) -> int:\n    return (x - y) * (x - y)"
def square_distanceDef : Definition :=
  ⟨"square_distance", ["x", "y"], (.binary .times (.binary .minus (.name "x") (.name "y")) (.binary .minus (.name "x") (.name "y")))⟩
theorem square_distance_parse : parse square_distanceSrc = some square_distanceDef := by rfl
theorem square_distance_checked (args : List Int) :
    (semantics square_distanceSrc args).map embed = some (executable square_distanceDef args) :=
  accepted _ _ square_distance_parse args

-- SHA256 9f418f40788312bc81900a737e21fb6ed269e43631cb0ad48f297fdbf5e68295
def p036Src : String := "def triangular_number(position: int) -> int:\n    \"\"\"\n    Generate the triangular number at the specified position.\n\n    Args:\n        position (int): The position of the triangular number to generate.\n\n    Returns:\n        int: The triangular number at the specified position.\n\n    Raises:\n        ValueError: If `position` is negative.\n\n    Examples:\n    >>> triangular_number(1)\n    1\n    >>> triangular_number(3)\n    6\n    >>> triangular_number(-1)\n    Traceback (most recent call last):\n        ...\n    ValueError: param `position` must be non-negative\n    \"\"\"\n    if position < 0:\n        raise ValueError(\"param `position` must be non-negative\")\n\n    return position * (position + 1) // 2"
def p036Def : Definition :=
  ⟨"triangular_number", ["position"], (.choose .negative (.name "position") .valueError (.binary .floorDiv (.binary .times (.name "position") (.binary .plus (.name "position") (.number 1))) (.number 2)))⟩
theorem p036_parse : parse p036Src = some p036Def := by rfl
theorem p036_checked (args : List Int) :
    (semantics p036Src args).map embed = some (executable p036Def args) :=
  accepted _ _ p036_parse args

-- SHA256 5f195d4251fbdc35dd119ac5600f088a9a4bd746663982966de27f2a49b1b6fe
def p056Src : String := "def signum(num: float) -> int:\n    \"\"\"\n    Applies signum function on the number\n\n    Custom test cases:\n    >>> signum(-10)\n    -1\n    >>> signum(10)\n    1\n    >>> signum(0)\n    0\n    >>> signum(-20.5)\n    -1\n    >>> signum(20.5)\n    1\n    >>> signum(-1e-6)\n    -1\n    >>> signum(1e-6)\n    1\n    >>> signum(\"Hello\")\n    Traceback (most recent call last):\n        ...\n    TypeError: '<' not supported between instances of 'str' and 'int'\n    >>> signum([])\n    Traceback (most recent call last):\n        ...\n    TypeError: '<' not supported between instances of 'list' and 'int'\n    \"\"\"\n    if num < 0:\n        return -1\n    return 1 if num else 0"
def p056Def : Definition :=
  ⟨"signum", ["num"], (.choose .negative (.name "num") (.neg (.number 1)) (.choose .nonzero (.name "num") (.number 1) (.number 0)))⟩
theorem p056_parse : parse p056Src = some p056Def := by rfl
theorem p056_checked (args : List Int) :
    (semantics p056Src args).map embed = some (executable p056Def args) :=
  accepted _ _ p056_parse args

end PyLean.Text
