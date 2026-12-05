const p=65537n, root=3n; const m=x=>(x%p+p)%p;const pow=(x,n)=>{let y=1n;for(;n;n>>=1n,x=m(x*x))if(n&1n)y=m(y*x);return y};const inv=x=>pow(m(x),p-2n);
let count=0;
// 1D coordinate factor of the 3D sampled Fourier identity. Include k=0,
// the signed boundary of the low alias and the far coarse Nyquist token.
for(let N=8n;N<=128n;N*=2n)for(let L=2n;L<=N/2n;L*=2n){
 const M=N/L,w=pow(root,(p-1n)/N),wc=pow(w,L);
 for(let t=0n;t<M;t++)for(let k=0n;k<N;k++){
 let s=0n;for(let j=0n;j<M;j++)s=m(s+pow(w,(N+(k-t))%N*L*j));
 if(s!==(k%M===t?M:0n))throw Error("alias projection"); count++;
 }
 for(let j=0n;j<M;j++){
 let fine=0n, coarse=0n;
 for(let k=0n;k<N;k++){
 const centered=k<=N/2n?k:k-N;
 if(4n*(centered<0n?-centered:centered)<M){
 const v=m(7n+centered*centered);fine=m(fine+v*pow(w,k*L*j));
 }
 }
 for(let k=0n;k<M;k++){
 const centered=k<=M/2n?k:k-M;
 if(4n*(centered<0n?-centered:centered)<M){
 const v=m(7n+centered*centered);coarse=m(coarse+v*pow(wc,k*j));
 }
 }
 if(m(fine*inv(N))!==m(coarse*inv(M)*inv(L)))throw Error("low alias extreme");count++;
 }
}
// Exact cutoff cancellation: ratio at one hot site, mean-zero first term.
// Cross-multiply the denominators; the second-order cost is quadratic in u.
for(let w=1n;w<=60n;w++)for(let u=-12n;u<=12n;u++)for(let d=0n;d<=w;d++){
 let a=w+u*d+u*u,b=w-u*d+u*u;
 if(a+b!==2n*w+2n*u*u || a*a+b*b!==2n*(w+u*u)**2n+2n*u*u*d*d)throw Error("cutoff moment");
 count+=2;
}
console.log(count+" exact sampled-alias and cutoff-moment identities");