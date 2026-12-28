// Issue 305, adjoint overlap. Li Botao, operator. OpenAI Codex GPT-6 /root.
// Integer enclosures of the midpoint rule in overlap_ward_cubic_integral_dec28.md.
// clang++ -O3 -std=c++20 -ftrapv check_overlap_ward_cubic_integral_dec28.cpp
// All endpoints are signed multiples of 2^-44. No floating point or libm.
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>

using wide = __int128;
constexpr int bits = 44;
constexpr wide unit = wide(1) << bits;
constexpr int n = 128;

static void require(bool ok) {
    if (!ok) std::abort();
}

struct interval {
    wide lo, hi;
    interval() : lo(0), hi(0) {}
    interval(int i) : lo(i * unit), hi(i * unit) {}
    interval(wide l, wide h) : lo(l), hi(h) {}
};

interval operator+(interval x, interval y) {
    return {x.lo + y.lo, x.hi + y.hi};
}

interval operator-(interval x, interval y) {
    return {x.lo - y.hi, x.hi - y.lo};
}

interval operator*(int i, interval x) {
    require(i >= 0);
    return {i*x.lo, i*x.hi};
}

// Signed right shift rounds toward minus infinity in C++20.
interval operator*(interval x, interval y) {
    wide l, h;
    if (x.lo >= 0 && y.lo >= 0) {
        l = x.lo*y.lo;
        h = x.hi*y.hi;
    } else {
        wide v[] = {x.lo*y.lo, x.lo*y.hi, x.hi*y.lo, x.hi*y.hi};
        l = h = v[0];
        for (int i = 1; i < 4; ++i) {
            if (v[i] < l) l = v[i];
            if (h < v[i]) h = v[i];
        }
    }
    return {l >> bits, (h + unit - 1) >> bits};
}

wide floor_div(wide x, wide y) {
    require(y > 0);
    return x >= 0 ? x/y : -((-x + y - 1)/y);
}

interval operator/(interval x, interval y) {
    require(y.lo > 0);
    return {floor_div(x.lo * unit, x.lo < 0 ? y.lo : y.hi),
           -floor_div(-x.hi * unit, x.hi < 0 ? y.hi : y.lo)};
}

wide isqrt(wide x) {
    wide l = 0, h = 8 * unit;
    require(0 <= x && x < h*h);
    while (h-l > 1) {
        wide m = (l+h)/2;
        if (m*m <= x) l = m;
        else h = m;
    }
    require(l*l <= x && x < (l+1)*(l+1));
    return l;
}

interval root(interval x) {
    return {isqrt(x.lo * unit), isqrt(x.hi * unit) + 1};
}

// cos((2j+1) pi/(2n)), by positive half angle and reflection.
std::array<interval, n> nodes() {
    std::array<interval, n> v{};
    for (int m = 1; m < n; m *= 2) {
        auto old = v;
        for (int j = 0; j < m; ++j) {
            v[j] = root((1 + old[j]) / 2);
            v[2*m-1-j] = 0 - v[j];
        }
    }
    for (int j = 0; j < n; ++j) {
        require(-unit < v[j].lo && v[j].lo <= v[j].hi && v[j].hi < unit);
        if (j) require(v[j].hi < v[j-1].lo);
    }
    return v;
}

// Twelve ordered choices of the first two axes. The other pair is symmetric.
// Return the sum of the twelve integrands, including the factor 1/3.
interval orbit(const std::array<interval, 4>& q) {
    interval a[4], h[4], u[4], B[4], S, W = 1;
    for (int i = 0; i < 4; ++i) {
        a[i] = 1-q[i];
        h[i] = (1+q[i]) / 2;
        u[i] = a[i]*(2-a[i]);
        W = W + 2*(a[i]*S);
        S = S+a[i];
    }
    for (int i = 0; i < 4; ++i) B[i] = S-a[i];
    const interval W2 = W*W;
    interval total;
    for (int i = 0; i < 4; ++i) {
        const interval ub = u[i]*B[i];
        for (int j = 0; j < 4; ++j) if (i != j) {
            int k = 0;
            while (k == i || k == j) ++k;
            const int l = 6-i-j-k;
            const interval bb = B[i]*B[j];
            const interval R = 3*(W*q[i]*bb)+6*(W*ub)-W2*q[i]-15*(ub*bb);
            const interval T0 = R+2*(q[i]*W*(3*bb-W))+W2*B[j];
            const interval T1 = u[j]*R+q[j]*W*(3*(ub*B[i])-W*q[i]*B[i]);
            const interval P = 2*(h[k]*u[l]+h[l]*u[k]-h[i]*u[j]-h[j]*u[i])
                             +(h[j]-h[i])*(u[k]+u[l])+(h[k]+h[l])*(u[j]-u[i]);
            total = total + 2*((h[k]+h[l])*u[i]*u[j]*T0)
                 - ((h[i]+h[l])*u[k]+(h[i]+h[k])*u[l])*u[j]*R + T1*P;
        }
    }
    return total/(6*(S*W2*W*root(W)));
}

int main() {
    const auto q = nodes();
    interval sum;
    std::int64_t count = 0, weight = 0;
    for (int i = 0; i < n; ++i)
    for (int j = i; j < n; ++j)
    for (int k = j; k < n; ++k)
    for (int l = k; l < n; ++l) {
        int d = 1, run = 1, prev = -1;
        for (int index : {i,j,k,l}) {
            run = index == prev ? run + 1 : 1;
            d *= run;
            prev = index;
        }
        const int m = 24/d;
        sum = sum + m*orbit({q[i],q[j],q[k],q[l]});
        ++count;
        weight += m;
    }
    require(count == std::int64_t(n)*(n+1)*(n+2)*(n+3)/24);
    require(weight == std::int64_t(n)*n*n*n);
    const wide den = 12*wide(weight)*unit;
    const wide lower = floor_div(sum.lo*1000000000, den);
    const wide upper = -floor_div(-sum.hi*1000000000, den);
    require(1616000 <= lower && lower <= upper && upper <= 1617000);
    std::printf("orbits %lld, points %lld, midpoint interval [%lld,%lld]/1000000000\n",
                (long long)count, (long long)weight, (long long)lower, (long long)upper);
}
