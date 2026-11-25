// MPFR lower and upper enclosures followed by a four-axis real cosine transform.
// Compile with -O2 -ffp-contract=off; no fast-math. IEEE binary64 is checked.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <mpfr.h>
#include <vector>

constexpr int period = 64, half = 32, side = 33, images = 1536;
constexpr int first = -120, last = 44, times = last - first + 1;
constexpr int total = side * side * side * side;
constexpr mpfr_rnd_t down = MPFR_RNDD, up = MPFR_RNDU;
struct Interval {
    mpfr_t lo, hi;
    Interval() {
        mpfr_init2(lo, 120);
        mpfr_init2(hi, 120);
    }
    ~Interval() {
        mpfr_clear(lo);
        mpfr_clear(hi);
    }
    Interval(const Interval &) = delete;
    Interval &operator=(const Interval &) = delete;
};
struct Heat {
    double lo, hi;
};
int offset(const std::array<int, 4> &x) {
    return ((x[0] * side + x[1]) * side + x[2]) * side + x[3];
}
int multiplicity(int n) { return n == 0 || n == half ? 1 : 2; }
using HeatTable = std::array<std::array<Heat, side>, times>;
using TimeTable = std::array<Heat, times>;

void enclose_axis_heat_sums(HeatTable &heat, TimeTable &t) {
    Interval pi, sinc_numerator, argument, term, sum;
    mpfr_const_pi(pi.lo, down);
    mpfr_const_pi(pi.hi, up);
    std::array<Interval, times> exact_times;
    for (int i = 0; i < times; ++i) {
        mpfr_set_si(argument.lo, first + i, down);
        mpfr_div_2ui(argument.lo, argument.lo, 2, down);
        mpfr_exp(exact_times[i].lo, argument.lo, down);
        mpfr_exp(exact_times[i].hi, argument.lo, up);
        t[i] = {mpfr_get_d(exact_times[i].lo, down), mpfr_get_d(exact_times[i].hi, up)};
        heat[i][0] = {1, 1};
    }
    // A single scalar heat factor is a sinc-squared sum over reciprocal images.
    for (int k = 1; k <= half; ++k) {
        mpfr_set_ui(argument.lo, k, down);
        mpfr_div_2ui(argument.lo, argument.lo, 6, down);
        mpfr_sinpi(sinc_numerator.lo, argument.lo, down);
        mpfr_sinpi(sinc_numerator.hi, argument.lo, up);
        mpfr_sqr(sinc_numerator.lo, sinc_numerator.lo, down);
        mpfr_sqr(sinc_numerator.hi, sinc_numerator.hi, up);
        mpfr_mul_2ui(sinc_numerator.lo, sinc_numerator.lo, 2, down);
        mpfr_mul_2ui(sinc_numerator.hi, sinc_numerator.hi, 2, up);
        std::array<Interval, 2 * images + 1> squared_momenta, sinc_weights;
        for (int m = -images; m <= images; ++m) {
            auto &momentum_squared = squared_momenta[m + images];
            auto &image_weight = sinc_weights[m + images];
            auto frequency_numerator = std::abs(period * m + k);
            mpfr_mul_ui(momentum_squared.lo, pi.lo, frequency_numerator, down);
            mpfr_div_2ui(momentum_squared.lo, momentum_squared.lo, 5, down);
            mpfr_mul_ui(momentum_squared.hi, pi.hi, frequency_numerator, up);
            mpfr_div_2ui(momentum_squared.hi, momentum_squared.hi, 5, up);
            mpfr_sqr(momentum_squared.lo, momentum_squared.lo, down);
            mpfr_sqr(momentum_squared.hi, momentum_squared.hi, up);
            mpfr_div(image_weight.lo, sinc_numerator.lo, momentum_squared.hi, down);
            mpfr_div(image_weight.hi, sinc_numerator.hi, momentum_squared.lo, up);
        }
        for (int i = 0; i < times; ++i) {
            mpfr_set_zero(sum.lo, 0);
            mpfr_set_zero(sum.hi, 0);
            for (int j = 0; j <= 2 * images; ++j) {
                const auto &momentum_squared = squared_momenta[j];
                const auto &image_weight = sinc_weights[j];
                mpfr_mul(argument.lo, exact_times[i].lo, momentum_squared.lo, down);
                if (mpfr_cmp_ui(argument.lo, 100) > 0) {
                    continue;
                }
                mpfr_mul(argument.hi, exact_times[i].hi, momentum_squared.hi, up);
                // Negation interchanges the upper and lower endpoints.
                mpfr_neg(argument.lo, argument.lo, up);
                mpfr_neg(argument.hi, argument.hi, down);
                mpfr_exp(term.lo, argument.hi, down);
                mpfr_exp(term.hi, argument.lo, up);
                mpfr_mul(term.lo, term.lo, image_weight.lo, down);
                mpfr_mul(term.hi, term.hi, image_weight.hi, up);
                mpfr_add(sum.lo, sum.lo, term.lo, down);
                mpfr_add(sum.hi, sum.hi, term.hi, up);
            }
            // All skipped exp terms have total weight <= exp(-100): Parseval.
            mpfr_set_ui_2exp(term.hi, 1, -140, up);
            mpfr_add(sum.hi, sum.hi, term.hi, up);
            heat[i][k] = {mpfr_get_d(sum.lo, down), mpfr_get_d(sum.hi, up)};
        }
    }
}

double sample_symbol(const HeatTable &heat, const TimeTable &t, std::vector<double> &values) {
    double max_error = 0;
    // Permutation symmetry reduces the quadrature to ordered four-tuples.
    for (int i0 = 0; i0 < side; ++i0) {
        for (int i1 = i0; i1 < side; ++i1) {
            for (int i2 = i1; i2 < side; ++i2) {
                for (int i3 = i2; i3 < side; ++i3) {
                    std::array<int, 4> x = {i0, i1, i2, i3};
                    if (i3 == 0) {
                        continue;
                    }
                    double lower = 1. / 6., upper = 1. / 6.;
                    for (int i = 0; i < times; ++i) {
                        const auto &h = heat[i];
                        lower += 0.25 * t[i].lo * h[i0].lo * h[i1].lo * h[i2].lo * h[i3].lo;
                        upper += 0.25 * t[i].hi * h[i0].hi * h[i1].hi * h[i2].hi * h[i3].hi;
                    }
                    // Includes sequential positive summation/roundoff and mathematical
                    // quadrature, reciprocal-image and time-tail errors (proved in text).
                    lower = lower * (1. - 2.e-12) - 3.e-12;
                    upper = upper * (1. + 2.e-12) + 3.e-12;
                    double vlo = 1. / upper, vhi = 1. / lower, mid = (vhi + vlo) * .5;
                    max_error = std::max(max_error, (vhi - vlo) * .51 + 1.e-14);
                    do {
                        values[offset(x)] = mid;
                    } while (std::next_permutation(x.begin(), x.end()));
                }
            }
        }
    }
    return max_error;
}

void cosine_transform(std::vector<double> &values) {
    Interval arg, term;
    std::vector<double> next(total);
    double matrix[side][side];
    for (int n = 0; n < side; ++n) {
        for (int k = 0; k < side; ++k) {
            mpfr_set_ui(arg.lo, n * k, down);
            mpfr_div_2ui(arg.lo, arg.lo, 5, down);
            mpfr_cospi(term.lo, arg.lo, MPFR_RNDN);
            matrix[n][k] = mpfr_get_d(term.lo, MPFR_RNDN) * multiplicity(k) / period;
        }
    }
    for (int stride = 1; stride <= side * side * side; stride *= side) {
        for (int base = 0; base < total; base += stride * side) {
            for (int off = 0; off < stride; ++off) {
                for (int n = 0; n < side; ++n) {
                    double value = 0;
                    for (int k = 0; k < side; ++k) {
                        value += matrix[n][k] * values[base + off + k * stride];
                    }
                    next[base + off + n * stride] = value;
                }
            }
        }
        values.swap(next);
    }
}

double adverse_second_moment(const std::vector<double> &values) {
    double bad = 0;
    for (int i = 0; i < side; ++i) {
        for (int j = 0; j < side; ++j) {
            for (int k = 0; k < side; ++k) {
                for (int l = 0; l < side; ++l) {
                    int r = i + j + k + l;
                    const double val = values[offset({i, j, k, l})];
                    if (val > 0) {
                        bad += double(multiplicity(i) * multiplicity(j) * multiplicity(k) *
                                      multiplicity(l)) *
                               r * r * val;
                    }
                }
            }
        }
    }
    return bad;
}

int main() {
    static_assert(std::numeric_limits<double>::is_iec559 &&
                  std::numeric_limits<double>::digits == 53);
    HeatTable heat;
    TimeTable t;
    enclose_axis_heat_sums(heat, t);
    std::vector<double> values(total);
    const double max_error = sample_symbol(heat, t, values);
    cosine_transform(values);
    const double bad = adverse_second_moment(values);
    double nearest = values[offset({1, 0, 0, 0})];
    // Discrete input errors have a Parseval bound, while cosine-transform
    // roundoff below 2e-13 per Fourier mode is bounded in weighted l1.
    double transform_error = 2.e-13 * std::pow(double(period), 4) * 128. * 128.;
    double weighted_error =
        std::sqrt(std::pow(double(period), 4)) * 128. * 128. * max_error + transform_error;
    std::printf("max_symbol_error %.12g\nnearest_alias %.12g\npositive_alias_moment "
                "%.12g\nweighted_numeric_error %.12g\n",
                max_error, nearest, bad, weighted_error);
    if (!(max_error < 2.e-10 && nearest < -.255 && bad < .99 && weighted_error < .08)) {
        return 1;
    }
}
