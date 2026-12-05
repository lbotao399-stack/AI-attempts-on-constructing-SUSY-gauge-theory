// Original/cofloor determinant identities in exact arithmetic; separate rational slope checks.
const p=1009,m=x=>((x%p)+p)%p,iv=x=>{x=m(x);if(!x)throw Error('zero');let r=1;for(let n=p-2;n;n>>=1,x=m(x*x))if(n&1)r=m(r*x);return r;};
const tr=a=>a[0].map((_,j)=>a.map(r=>r[j])),dg=(...a)=>a.map((x,i)=>a.map((_,j)=>i===j?x:0));
const ad=(a,b,c=1)=>a.map((r,i)=>r.map((x,j)=>m(x+c*b[i][j]))),mm=(...a)=>a.reduce((u,b)=>u.map(r=>tr(b).map(c=>m(r.reduce((s,x,j)=>s+x*c[j],0)))));
function de(a){let n=a.length,b=a.map(r=>r.slice()),d=1;for(let i=0;i<n;i++){let j=b.findIndex((r,k)=>k>=i&&r[i]);if(j<0)return 0;if(j!==i){[b[i],b[j]]=[b[j],b[i]];d=m(-d);}const x=b[i][i],y=iv(x);d=m(d*x);for(let k=i+1;k<n;k++){let v=m(b[k][i]*y);for(let l=i;l<n;l++)b[k][l]=m(b[k][l]-v*b[i][l]);}}return d;}
const ci=t=>[m(2*t*iv(1+t*t)),m((1-t*t)*iv(1+t*t))];
const gw=(s,c)=>[[m(s*s),m(s*c)],[m(-s*c),m(s*s)]];
let n=0;
function eq(a,b){if(Array.isArray(a)){a.forEach((x,i)=>eq(x,b[i]));return;}if(m(a-b))throw Error("not equal "+[a,b,n]);n++;}
for(let i=2;i<=10;i++)for(let j=11;j<=14;j++)for(let t=2;t<=8;t++)for(let u=2;u<=7;u++)for(let h=2;h<=7;h++){
 const [s,c]=ci(i),[r,q]=ci(j),[x,y]=ci(t),[z,w]=ci(u),a=iv(h),f=iv(h+1);
 const d1=gw(s,c),d2=gw(r,q),DH=d1.map(z=>[...z,0,0]).concat(d2.map(z=>[0,0,...z]));
 const D=dg(0,0,0,0,0,0);for(let g=0;g<4;g++)for(let k=0;k<4;k++)D[g+2][k+2]=DH[g][k];
 const Q=[[y,0,x*w,0,x*z,0],[0,y,0,x*w,0,x*z],[0,0,-z,0,w,0],[0,0,0,-z,0,w]].map(z=>z.map(m));
 const P=mm(tr(Q),Q),A=ad(D,P,a),DHinv=[[1,m(-c*iv(s)),0,0],[m(c*iv(s)),1,0,0],[0,0,1,m(-q*iv(r))],[0,0,m(q*iv(r)),1]];
 eq(mm(Q,tr(Q)),dg(1,1,1,1));
 eq(mm(DH,DHinv),dg(1,1,1,1));
 const U=Q.map(z=>z.slice(0,2)),R=mm(tr(U),U),V=Q.slice(2).map(z=>z.slice(2));
 const Mc=ad(dg(1,1),mm(V,DHinv,tr(V)),a),base=m(m(m(a*a)*de(R))*de(DH));
 eq(de(A),m(base*de(Mc)));
 const AK=ad(D,mm(tr(Q.slice(0,2)),Q.slice(0,2)),a);
 eq(de(AK),base);
 for(const type of [0,1,2]){
   const E=dg(1,1,type>0?1:0,type>0?1:0,type>1?1:0,type>1?1:0),F=ad(D,E,f);
   const f1=m(1+2*f+m(f*f)*iv(m(s*s))),f2=m(1+2*f+m(f*f)*iv(m(r*r)));
   const expected=m(m(m(f*f)*de(DH))*(type>0?f1:1)*(type>1?f2:1));
   eq(de(F),expected);
 }
}
for(let a=1n;a<=12n;a++)for(let b=15n;b<=27n;b++)for(let s=1n;s<=10n;s++)for(let e=11n;e<=19n;e++){
 // m=a/b, sigma=s/e. f²=(b² s²+2ab s²+a² e²)/(b²s²).
 const d=b*b*s*s,F=d+2n*a*b*s*s+a*a*e*e,T=a*b*s*s+a*a*e*e;
 if(d*b < (F-T)*b-a*F)throw Error('slope bound');
 if(T<0n||T>F||F<d)throw Error('positive slope');
 n+=2;
}
console.log(n+" exact null-capture Jacobi, finite-floor and excess-slope checks");
