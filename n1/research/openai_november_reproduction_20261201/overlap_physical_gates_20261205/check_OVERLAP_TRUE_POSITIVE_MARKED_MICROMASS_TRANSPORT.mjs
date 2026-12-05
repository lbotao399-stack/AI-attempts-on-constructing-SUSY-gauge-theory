let n=0;
for(let D=2n;D<=40n;D++)for(let a=1n;a<D;a++)for(let b=a;b<D;b++)for(let L=0n;L<=17n;L++){
 const A=17n*a*a+(D*D-a*a)*L,B=17n*b*b+(D*D-b*b)*L;
 // P_m' / P_m = b A / (a B), kernel bounds a/b ... b/a.
 if(b*b*A<a*a*B||A>B)throw Error("positive Poisson comparison");
 const xy=17n-2n*L; // cos theta with denominator 17 up to harmless sign
 const lhs=(D+a)**2n+2n*(D-a)*(D+a)*(2n*L-17n)/17n+(D-a)**2n; // exact scaling handled below
 const scaled=17n*((D+a)**2n+(D-a)**2n)-2n*(D-a)*(D+a)*xy;
 if(scaled!==4n*A)throw Error("Ward Poisson scaling");
 n+=3;
}
// Genuine nonnormal compression with unequal diagonal L and orthogonal V=(0,-1;1,0).
for(let d=2n;d<40n;d++)for(let p=1n;p<d;p++)for(let q=1n;q<d;q++){
 const s=d*d,a=s-p*p,b=-p*q,c=p*q,e=s-q*q; // C times d²
 const M=s*s-a*a-c*c,N=s*s-b*b-e*e,U=-(a*b+c*e);
 if(M<0n||N<0n||M*N<U*U)throw Error("terminal compression contractivity");
 n++;
}
console.log(n+" exact nonnormal contact and positive Ward mass-kernel checks");
