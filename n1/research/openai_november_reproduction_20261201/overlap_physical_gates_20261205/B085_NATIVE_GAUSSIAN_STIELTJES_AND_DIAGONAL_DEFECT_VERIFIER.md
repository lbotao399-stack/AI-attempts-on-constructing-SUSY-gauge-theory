# Direct lattice Gaussian Fourier sign check

Ordinary JavaScript. Expected check counts by N=12,18,24: 20,736; 69,984; 165,888. Direct original periodic gauge and antiperiodic free overlap temporal momenta at native t,t±1; checks all spatial-mode channels, no spectral-density integration or continuity estimate. This numerical replay uses double precision with a stated tolerance and is not an exact sign proof. It omits common spin/color prefactors.

```js
for(const N of [12,18,24]){
 const T=N/3,Z=[0,0,0],E=[0,0,0],D=[0,0,0];let checks=0;
 for(let ix=0;ix<N;ix++)for(let iy=0;iy<N;iy++)for(let iz=0;iz<N;iz++){
  let k=[ix,iy,iz].map(n=>2*Math.PI*(n>N/2?n-N:n)/N);
  let c=k.map(x=>Math.cos(x/2)), ht=k.map(x=>2*Math.sin(x/2)), sn=k.map(Math.sin);
  let b=[c[1]*c[2],c[2]*c[0],c[0]*c[1]], K2=ht.reduce((s,x)=>s+x*x,0), q2=sn.reduce((s,x)=>s+x*x,0), h=K2/2;
  let A_E=0,A_B=0,A_M=0;
  for(let i=0;i<3;i++){A_E+=(1+K2/4)*c[i]**2*(K2-ht[i]**2);A_B+=b[i]**2*(K2-ht[i]**2);for(let j=0;j<3;j++)if(i!==j){let m=3-i-j;A_M+=c[i]*b[j]*ht[m]*sn[m]}}
  let e=[],bb=[],eb=[];
  for(let d=-1;d<=1;d++){
   let z=T+d,B=0,Bd=0,F0=0,F1=0;
   for(let n=0;n<N;n++){
    let po=2*Math.PI*n/N,pa=2*Math.PI*(n+.5)/N,den=4*Math.sin(po/2)**2+K2;
    if(den>0){B+=Math.cos(po*z)/den;Bd+=Math.sin(po*z)*Math.sin(po)/den}
    let y=1-Math.cos(pa),g=1/(y+h-1+Math.sqrt((h-1)**2+q2+2*h*y));
    F0+=Math.cos(pa*z)*g;F1+=Math.sin(pa*z)*Math.sin(pa)*g;
   }
   e.push((A_E*B+(K2===0?3:0))*F1/N**2);
   bb.push(A_B*B*F1/N**2);
   eb.push(A_M*Bd*F0/N**2);
   Z[d+1]+=e[d+1]+bb[d+1]+2*eb[d+1]; E[d+1]+=e[d+1]+eb[d+1];D[d+1]+=e[d+1]-bb[d+1];
  }
  for(let A of [e,bb,eb]){if(A.some(x=>x < -1e-12) || A[0]+1e-12 < A[2]) throw [N,k,A];checks+=(3+1)}
 }
 console.log({N,checks,c2N4:Z[1]*N,minusTauN5:(E[0]-E[2])/2*N*N,diagDiffSlope:(D[0]-D[2])/2/N**3});
}
```
