// Exact Fejer identities, noncommuting divided differences and radial-excess inequalities.
const p=1009,m=x=>((x%p)+p)%p,iv=x=>{x=m(x);if(!x)throw Error('zero');let r=1;for(let n=p-2;n;n>>=1,x=m(x*x))if(n&1)r=m(r*x);return r;};
const tr=a=>a[0].map((_,j)=>a.map(r=>r[j])),dg=(...a)=>a.map((x,i)=>a.map((_,j)=>i===j?x:0));
const add=(a,b,c=1)=>a.map((r,i)=>r.map((x,j)=>m(x+c*b[i][j]))),sc=(a,c)=>a.map(r=>r.map(x=>m(c*x)));
const mm=(...a)=>a.reduce((u,b)=>u.map(r=>tr(b).map(c=>m(r.reduce((s,x,j)=>s+x*c[j],0)))));
const ci=t=>[m(2*t*iv(1+t*t)),m((1-t*t)*iv(1+t*t))];
function eq(a,b){if(Array.isArray(a)){a.forEach((x,i)=>eq(x,b[i]));return;}if(m(a-b))throw Error("not equal "+[a,b,n]);n++;}
let n=0;
const power=(x,k)=>{let a=1;for(;k;k>>=1,x=m(x*x))if(k&1)a=m(a*x);return a};
function poly(x,M){
 const y=m(1-2*x*x),t=[1,y];
 for(let k=2;k<=M;k++)t.push(m(2*y*t[k-1]-t[k-2]));
 const B=iv(M);let w=B;
 for(let j=1;j<M;j++)w=m(w+2*B*m(1-j*B)*t[j]);
 eq(m((1-y)*w),m(m(B*B)*(1-t[M])));
 return w;
}
function F(x,M,q){if(!x)return 0;return m((1-power(poly(x,M),q))*iv(x))}
for(let M=2;M<=31;M++)for(let q=1;q<=4;q++)for(let x=1;x<=45;x++){
 const y=m(3*x+1),v=m(5*x+2),w=m(7*x+3),[s,c]=ci(q+M);
 let O=[[c,s],[-s,c]],R=[[s,c],[-c,s]];
 const H=mm(O,dg(x,y),tr(O)),H0=mm(R,dg(v,w),tr(R));
 const Fx=F(x,M,q),Fy=F(y,M,q),Fv=F(v,M,q),Fw=F(w,M,q);
 eq(m(x*Fx+power(poly(x,M),q)),1);
 eq(F(m(-x),M,q),m(-Fx));
 const FD=add(mm(O,dg(Fx,Fy),tr(O)),mm(R,dg(Fv,Fw),tr(R)),-1),D=mm(tr(O),add(H,H0,-1),R),E=mm(tr(O),FD,R);
 const src=[x,y],dst=[v,w],f=[Fx,Fy],g=[Fv,Fw];
 for(let i=0;i<2;i++)for(let j=0;j<2;j++)eq(m(E[i][j]*(src[i]-dst[j])),m(D[i][j]*(f[i]-g[j])));
}
for(let a=0n;a<=12n;a++)for(let b=0n;b<=a;b++)for(let c=0n;c<=b;c++)for(let d=0n;d<=c;d++)for(let z=0n;z<=d;z++){
 const u=[a,b,c,d,z],U=b+c+d+z;
 const pair=u.reduce((t,x,i)=>t+u.slice(i+1).reduce((o,y)=>o+x*y,0n),0n);
 if(2n*pair<U*U||4n*u.reduce((s,x)=>s*(1n+x),1n)<(2n+U)**2n)throw Error('radial excess lower');
 n+=2;
}
console.log(n+" exact physical-window polynomial, noncommuting S2 and radial-pressure excess checks");
