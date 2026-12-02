// Separated four-leaf Ward rows on the complete flat-holonomy saddle.
// Input lines: theta_0 theta_1 theta_2 theta_3 (adjoint boundary angles).
#include <array>
#include <cmath>
#include <complex>
#include <iomanip>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Rows = std::array<long double, 6>;
using Angle = std::array<double, 4>;
using Complex = std::complex<double>;
const double pi = std::acos(-1.0);

struct Mode {
    double electric, magnetic, mixed, spin, g, f, sinh_g, a;
    double winding_g, winding_f, arc_g[2], arc_f[2];
    long double bulk;
};

Mode mode(double x, double y, double z, double m, int n) {
    // Each argument is 1-cos(k_i). The source sums span all six planes.
    const double s = x+y+z, ss = x*(2-x)+y*(2-y)+z*(2-z);
    const double a = 1+m+s;
    const double offset = ((m+s)*(m+s)+ss)/(2*a);
    const double sf = std::sqrt(offset*(2+offset)), sg = std::sqrt(s*(2+s));
    const double f = std::log1p(offset+sf), g = std::log1p(s+sg);
    const double cx = 1-x/2, cy = 1-y/2, cz = 1-z/2;
    const double mag = 2*(cx*cy*(x+y)+cx*cz*(x+z)+cy*cz*(y+z));
    const double elec = (2+s)*(cx*(y+z)+cy*(x+z)+cz*(x+y));
    const double af = std::exp(-n*f/3), ag = std::exp(-n*g/3);
    return {elec, mag, mag*sg/sf, (m+s-offset)/sf, g, f, sg, a,
            ag*ag*ag, af*af*af, {ag,ag*ag}, {af,af*af},
            n*(std::log1p(m+s)+f-g)};
}

void add_arcs(Rows& out, const Mode& k, Complex phase) {
    const Complex gauge[2] = {1.0/(1.0-std::conj(phase)*k.winding_g),
                               phase/(1.0-phase*k.winding_g)};
    const Complex fermion[2] = {1.0/(1.0+phase*k.winding_f),
                  std::conj(phase)/(1.0+std::conj(phase)*k.winding_f)};
    for (int i=0; i<2; ++i) for (int j=0; j<2; ++j) {
        const int photon = 1-2*i, direction = 1-2*j;
        const double weight = (gauge[i]*fermion[j]).real()
                 * k.arc_g[i]*k.arc_f[j]/(4*k.a*k.sinh_g);
        const double diff = -std::sinh(photon*k.g+direction*k.f);
        const double cross = photon*direction*k.mixed;
        for (int row=0; row<2; ++row) {
            const double spin = (1-2*row)*direction*k.spin;
            const double electric = k.electric*(1-spin)+cross;
            const double full = electric+k.magnetic*(1+spin)+cross;
            out[3*row] += weight*full;
            out[3*row+1] += weight*diff*full;
            out[3*row+2] += weight*diff*electric;
        }
    }
}

class Flat {
    int n;
    double m;
    std::vector<long double> center_log;
    std::vector<double> spatial(double theta) const {
        std::vector<double> result(n);
        for (int i=0; i<n; ++i) {
            const double half = std::sin((2*pi*(i<=n/2?i:i-n)+theta)/(2*n));
            result[i] = 2*half*half;
        }
        return result;
    }
    static long double winding_log(double a, double b, double phi, bool zero) {
        // |1+b exp(i phi)|^2 / |1-a exp(i phi)|^2.
        // The reference gauge zero mode has its zero factor removed.
        const double c = std::cos(phi/2), s = std::sin(phi/2);
        const double fermion = (1-b)*(1-b)+4*b*c*c;
        const double gauge = zero ? 1 : (1-a)*(1-a)+4*a*s*s;
        return std::log(fermion)-std::log(gauge);
    }
public:
    Rows neutral{}, compact{}, harmonic{};
    Flat(int period, double mass): n(period), m(mass) {
        if (n<9 || n%3 || m==0 || std::abs(m)>1./2592)
            throw std::invalid_argument("requires period >=9 divisible by 3 and nonzero mass in the cap");
        auto y = spatial(0);
        for (int i=0; i<n; ++i) for (int j=0; j<n; ++j) for (int l=0; l<n; ++l) {
            const auto k = mode(y[i],y[j],y[l],m,n);
            const bool zero = i==0 && j==0 && l==0;
            center_log.push_back(k.bulk+winding_log(k.winding_g,k.winding_f,0,zero));
            if (!zero) add_arcs(neutral,k,1);
        }
        compact=neutral;
        const double a=1+m;
        for (int i=0; i<2; ++i) {
            const double v=3*std::pow(a,(i==0?n/3:2*n/3)-1)/(n*(1+std::pow(a,n)));
            const double t=(1-2*i)*(a-1/a)/2;
            for (int j=0; j<3; ++j) {
                const double val = j==0?v:v*t;
                neutral[i*3+j]+=val;
                compact[i*3+j]+=2*val/3;
                if (j!=2) compact[(1-i)*3+j]+=val/3;
            }
        }
        for (int i=0; i<6; ++i) harmonic[i]=compact[i]-neutral[i];
    }
    // Each of the three colors has weight 1/3 in these common spin-row units.
    // W_N times the flat Pfaffian ratio multiplies the same-history subtraction.
    std::pair<long double,Rows> evaluate(const Angle& theta) const {
        auto x=spatial(theta[1]), y=spatial(theta[2]), z=spatial(theta[3]);
        const Complex phase=std::polar(1.0,theta[0]);
        long double log_weight=0;
        Rows charged{};
        size_t idx=0;
        for (double u:x) for (double v:y) for (double w:z) {
            const auto k=mode(u,v,w,m,n);
            if (k.sinh_g==0 && theta[0]==0) throw std::domain_error("central angle");
            log_weight += k.bulk+winding_log(k.winding_g,k.winding_f,theta[0],false)-center_log[idx++];
            if (k.sinh_g>0) add_arcs(charged,k,phase);
        }
        Rows rows{};
        for (int i=0;i<6;++i) rows[i]=(neutral[i]+2*charged[i])/3;
        return {std::exp(2*log_weight),rows};
    }
};

int main(int argc,char** argv) {
    if (argc!=3) return 2;
    const Flat flat(std::stoi(argv[1]),std::stod(argv[2]));
    std::cout<<std::setprecision(18);
    for (auto row:{flat.compact,flat.harmonic}) {
        for (auto entry:row) std::cout<<entry<<' ';
        std::cout<<'\n';
    }
    Angle theta;
    while (std::cin>>theta[0]>>theta[1]>>theta[2]>>theta[3]) {
        const auto result=flat.evaluate(theta);
        std::cout<<result.first;
        for (auto entry:result.second) std::cout<<' '<<entry;
        std::cout<<'\n';
    }
    return std::cin.eof()?0:2;
}
