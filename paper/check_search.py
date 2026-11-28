"""Numerical checks for the one-dimensional renewal-search note. Python 3, stdlib."""
from math import erf, erfc, isclose, sqrt


def midpoints(function, low, high, steps=30000):
    width = (high - low) / steps
    return width * sum(function(low + (i + 0.5) * width) for i in range(steps))


def check_green_kernel(x, time, diffusion):
    length = sqrt(4 * diffusion * time)
    direct = midpoints(lambda s: erf(x / sqrt(4 * diffusion * s)), 0, time)

    def kernel(y):
        return min(x, y) * erfc(y / length) / diffusion

    # Split at the kink. Beyond x + 12 length the omitted tail is negligible.
    green = midpoints(kernel, 0, x) + midpoints(kernel, x, x + 12 * length)
    print(f"x={x:g}, t={time:g}, D={diffusion:g}: direct={direct:.9g}, Green={green:.9g}")
    assert isclose(direct, green, rel_tol=1e-6)


def check_lomax(clock_scale):
    # Target scale and D are one. Both gamma shapes are three.
    def average(u):
        x = u / (1 - u)
        density = 5 / (1 + x) ** 6
        conditional_time = x * (clock_scale + x) ** 2 / (2 * clock_scale)
        return density * conditional_time / (1 - u) ** 2

    value = midpoints(average, 0, 1)
    expected = (clock_scale + 1 / clock_scale) / 8 + 1 / 6
    print(f"clock scale={clock_scale:g}: integral={value:.10f}, exact={expected:.10f}")
    assert isclose(value, expected, rel_tol=1e-8)
    return value


if __name__ == "__main__":
    for parameters in [(0.25, 1, 1), (1, 0.5, 2), (2, 3, 0.7)]:
        check_green_kernel(*parameters)
    low, matched, high = [check_lomax(scale) for scale in (0.5, 1, 2)]
    assert isclose(matched, 5 / 12, rel_tol=1e-8) and matched < min(low, high)
