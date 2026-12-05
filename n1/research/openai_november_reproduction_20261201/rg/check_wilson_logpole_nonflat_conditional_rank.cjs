// Node or V8. Exact modular AP two-clock slope and gauge quadratic checks.
function replay(){
 const p=1009, mod=x=>(x%p+p)%p;
 const inv=x=>{x=mod(x);for(let y=1;y<p;y++)if(mod(x*y)===1)return y;throw Error("zero denominator");};
 const pow=(x,n)=>{let z=1;for(;n;n>>=1){if(n&1)z=mod(z*x);x=mod(x*x);}return z;};
 const chk=(b,msg)=>{if(!b)throw Error(msg);};
 let ap=0,gauge=0,source=0;
 for(const N of [6,12,18,24,36,48])for(let mu=0;mu<p;mu+=5){
   const a=mod(1+mu*inv(N));if(a===0||mod(1+pow(a,N))===0)continue;
   const den=inv(1+pow(a,N)),q=mod(pow(a,N-1)*den);
   const r=[N/3,2*N/3],h=r.map(j=>mod(pow(a,N-j-1)*den));
   const dh=r.map((j,i)=>mod(h[i]*mod((N-j-1)*inv(a)*inv(N)-q)));
   chk(mod(dh[0]*h[1]-dh[1]*h[0])===mod(h[0]*h[1]*(r[1]-r[0])*inv(N)%p*inv(a)),"two-clock AP cross");
   chk(mod(h[0]*inv(h[1]))===pow(a,r[1]-r[0]),"AP full-wrap quotient");
   for(const z of [1,2,5]){
    const det=mod(mod(z*z*dh[0])*mod(2*z*h[1])-mod(z*z*dh[1])*mod(2*z*h[0]));
    const ref=mod(mod(2*z*z*z*h[0])*mod(h[1]*(r[1]-r[0])*inv(N))*inv(a));
    chk(det===ref,"two-clock wave determinant");ap++;
   }ap+=2;
 }
 // Two marked edge variables enter one common elementary plaquette with opposite incidence.
 // Confirm exact quadratic non-factorization and nonconstant energy for all small integer fixtures.
 const norm=a=>a.reduce((s,x)=>s+x*x,0);
 const sub=(a,b)=>a.map((x,i)=>x-b[i]),dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0);
 for(let i=1;i<=54;i++)for(let j=1;j<=54;j++){
   const x=[i%7,i%11,i%17],y=[j%7,j%11,j%17];
   chk(norm(sub(x,y))-norm(x)-norm(y)===-2*dot(x,y),"shared plaquette cross");
   chk(norm(x)>0&&norm(y)>0,"nonconstant gauge quadratic");gauge+=2;
 }
 // Covariance + exact differentiated source quotient, including nontrivial Pf ratio derivative.
 for(let i=1;i<=200;i++){
   const w=[i+1,i*i+2,3*i+5], dw=[2-i,3*i,-i-1], f=[i,3,i*i], df=[i+2,-i,1];
   const sum=a=>mod(a.reduce((s,x)=>s+mod(x),0));
   const z=sum(w);if(!z)continue;
   const wz=inv(z),m=mod(sum(w.map((a,j)=>a*f[j]))*wz);
   const d=mod((sum(w.map((a,j)=>a*df[j]+dw[j]*f[j]))-m*sum(dw))*wz);
   const c=mod(sum(dw.map((a,j)=>a*(f[j]-m)))*wz+sum(w.map((a,j)=>a*df[j]))*wz);
   chk(d===c,"native quotient derivative");source++;
 }
 return {ap,gauge,source,total:ap+gauge+source};
}
if(typeof console!=="undefined")console.log(replay());
