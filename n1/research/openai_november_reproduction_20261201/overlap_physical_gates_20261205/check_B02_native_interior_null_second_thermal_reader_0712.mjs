// Rational checks of the exact second polar coefficient and AP row support.
let checks=0;
const prime=1009;
const mod=x=>((x%prime)+prime)%prime;
const pow=(x,k)=>{let a=1;for(x=mod(x);k;k>>=1,x=mod(x*x))if(k&1)a=mod(a*x);return a};
const div=(x,y)=>mod(x*pow(y,prime-2));
const mat=(n,f)=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>mod(f(i,j))));
const sum=(a,b)=>mat(a.length,(i,j)=>a[i][j]+b[i][j]);
const scl=(a,c)=>mat(a.length,(i,j)=>c*a[i][j]);
const mul=(a,b)=>mat(a.length,(i,j)=>a[i].reduce((s,x,k)=>s+x*b[k][j],0));
const tr=a=>mat(a.length,(i,j)=>a[j][i]);
const dia=a=>mat(a.length,(i,j)=>i===j?a[i]:0);
const eq=(a,b)=>{if(mod(a-b)!==0)throw Error('check '+checks+': '+a+' != '+b);checks++};
const cmp=(a,b)=>{for(let i=0;i<a.length;i++)for(let j=0;j<a.length;j++)eq(a[i][j],b[i][j]);};
for(let z=1;z<=145;z++){
 const n=5, d=[1,1,1,2+z%9,3+z%11], signs=[-1,1,-1,1,-1];
 const X0=dia(d.map((x,i)=>signs[i]*x));
 const h=mat(n,(i,j)=>((17*i+29*j+31*z+11*i*j*z)%83)-41);
 const k=mat(n,(i,j)=>((23*i+17*j+31*z+7*i*j*z)%77)-38);
 const A1=sum(mul(tr(h),X0),mul(tr(X0),h));
 const A2=sum(sum(mul(tr(k),X0),mul(tr(X0),k)),mul(tr(h),h));
 // Independent Sylvester series for sqrt(A), then ordinary inverse series.
 const B=mat(n,(i,j)=>div(A1[i][j],d[i]+d[j]));
 const B2=mul(B,B);
 const C=mat(n,(i,j)=>div(A2[i][j]-B2[i][j],d[i]+d[j]));
 const F0=dia(d.map(x=>div(1,x)));
 const F1=scl(mul(mul(F0,B),F0),-1);
 const F2=mul(mul(F0,sum(mul(mul(B,F0),B),scl(C,-1))),F0);
 const V1=sum(mul(h,F0),mul(X0,F1));
 const V2=sum(sum(mul(k,F0),mul(h,F1)),mul(X0,F2));
 const g1=dia(d.map(x=>div(1,x*(x+1))));
 const g2=dia(d.map(x=>div(x+2,2*x*(x+1)*(x+1))));
 const target1=scl(sum(h,scl(mul(mul(X0,tr(h)),X0),-1)),div(1,2));
 const target2=sum(sum(k,scl(mul(mul(h,g1),A1),-1)),mul(X0,sum(mul(mul(A1,g2),A1),scl(A2,-div(1,2)))));
 for(let i=0;i<3;i++)for(let j=0;j<3;j++){eq(V1[i][j],target1[i][j]);eq(V2[i][j],target2[i][j]);}
}
for(let m=2;m<=22;m++){
 const T=2*m,n=2*T;
 const time=t=>((t%T)+T)%T;
 const I=(t,ch)=>time(t)+ch*T;
 const W=mat(n,(i,j)=>{
   let t=i%T, chi=(i/T)|0;
   if(((j/T)|0)!==chi)return 0;
   const u=chi===0?time(t+1):time(t-1);
   if(j%T!==u)return 0;
   return (chi===0?t===T-1:t===0)?1:-1;
 });
 const Ys=mat(n,(i,j)=>i%T===j%T&&((i/T)|0)!==((j/T)|0)?(7*i+13*j+3):0);
 const Yt=mat(n,(i,j)=>W[i][j]===0?0:(17*i+3*j+11));
 const Y=sum(Ys,Yt), V=scl(sum(Y,scl(mul(mul(W,tr(Y)),W),-1)),div(1,2));
 for(let t=0;t<T;t++)for(let s=0;s<T;s++)if(t!==s){eq(V[I(t,0)][I(s,1)],0);eq(V[I(t,1)][I(s,0)],0);}
 for(const M of [W,V]){
   eq(M[I(1,1)][I(m,1)],0);eq(M[I(0,0)][I(1-m,0)],0);
   eq(M[I(0,0)][I(m,1)],0);eq(M[I(1-m,1)][I(1,0)],0);
 }
}
// Exact annulus margins on the real Wilson shells, and lower allowed winding lengths for overlapping first-tangent endpoints.
for(const b of [2,4,6]) if(12*(b*b+1)-25*b<=0)throw Error('annulus');else checks++;
for(let T=22;T<=120;T+=2)for(let d=-10;d<=10;d++)for(let w=-5;w<=5;w++)if(w){
 if(Math.abs(d+w*T)<T-10)throw Error('winding');
 checks++;
}
console.log(checks+' exact polar multiplier and AP support checks passed.');
