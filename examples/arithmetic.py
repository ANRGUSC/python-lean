def finish(start: int, duration: int) -> int:
    return start + duration


def slack(deadline: int, start: int, duration: int) -> int:
    return deadline - (start + duration)


def square_distance(x: int, y: int) -> int:
    return (x - y) * (x - y)
