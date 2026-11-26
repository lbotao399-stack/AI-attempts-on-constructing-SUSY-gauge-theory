/* Direct binary64 dot products for the a posteriori LDL* residual. */
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#define TILE 32
/* M and L are complex128 in Fortran order; target is Hermitian, also Fortran. */
double lower_residual(int n, const double *m, const double *l, const double *target,
                      const int32_t *order, double shift) {
    double largest = 0;
#ifdef _OPENMP
#pragma omp parallel for schedule(dynamic) reduction(max:largest)
#endif
    for (int first = 0; first < n; first += TILE) {
        int height = n-first < TILE ? n-first : TILE;
        for (int second = 0; second <= first; second += TILE) {
            int width = n-second < TILE ? n-second : TILE;
            double re[TILE][TILE]={{0}}, im[TILE][TILE]={{0}};
            /* L is unit lower triangular: later k are exactly zero on the right. */
            for (int k=0; k<second+width; ++k) {
                const double *left=m+2*((size_t)k*n+first);
                const double *right=l+2*((size_t)k*n+second);
                for(int i=0; i<height; ++i) {
                    double ar=left[2*i], ai=left[2*i+1];
                    for(int j=0; j<width; ++j) {
                        re[i][j] += ar*right[2*j]+ai*right[2*j+1];
                        im[i][j] += ai*right[2*j]-ar*right[2*j+1];
                    }
                }
            }
            for(int i=0; i<height; ++i) for(int j=0; j<width; ++j) {
                int x=first+i, y=second+j;
                if(y>x) continue;
                const double *t=target+2*((size_t)order[y]*n+order[x]);
                double e=fabs(re[i][j]-(t[0]+(x==y?shift:0.0)))+fabs(im[i][j]-t[1]);
                if(!isfinite(e)) e=INFINITY;
                if(e>largest) largest=e;
            }
        }
    }
    return largest;
}
