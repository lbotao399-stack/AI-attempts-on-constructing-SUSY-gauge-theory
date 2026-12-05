const ab=x=>x<0n?-x:x,g=(a,b)=>b?g(b,a%b):ab(a);
class Q{constructor(n,d=1n){if(d<0n){n=-n;d=-d}const k=g(n,d);this.n=n/k;this.d=d/k}
 add(y){return new Q(this.n*y.d+y.n*this.d,this.d*y.d)} sub(y){return this.add(new Q(-y.n,y.d))}
 mul(y){return new Q(this.n*y.n,this.d*y.d)} le(y){return this.n*y.d<=y.n*this.d}
 eq(y){return this.n===y.n&&this.d===y.d} abs(){return new Q(ab(this.n),this.d)}}
const q=(x,d)=>new Q(BigInt(x),d===undefined?1n:BigInt(d)),z=q(0),one=q(1),half=q(1,2);
const sum=A=>A.reduce((x,y)=>x+y,0n), qs=A=>A.reduce((x,y)=>x.add(y),z);
let n=0;const ok=x=>{if(!x)throw Error("fixture "+n);++n;};
for(let s=1;s<=24;s++)for(let t=1;t<=21;t++){
 const T=[s+2,t+3,s+t+1,s*t+4].map(BigInt),A=[s%5-2,t%7-3,(s+t)%4,s%3-1].map(BigInt),
 B=[(s+t)%5-2,(s*t)%4-1,t%3-1,s%5-2].map(BigInt);
 const AA=A.map(ab),BB=B.map(ab),base=T.map((v,i)=>v*AA[i]),bridge=T.map((v,i)=>v*BB[i]),H=sum(base);
 if(H===0n||sum(bridge)===0n)continue;
 const init=base.map(x=>q(x,H)),drift=q(sum(T.map((w,i)=>w*ab(AA[i]-BB[i]))),H);
 const mask=j=>j%2===0?1:2;
 function K(W,i,j){
   const h=i^mask(j),den=W[i]+W[h];
   return [[i,den?q(W[i],den):one],[h,den?q(W[h],den):z]];
 }
 for(let j=0;j<2;j++){
   const term=qs(init.map((r,i)=>r.mul(half).mul(qs(K(base,i,j).map(([h,v],m)=>v.sub(K(bridge,i,j)[m][1]).abs())))));
   ok(term.le(drift));
   const out=[z,z,z,z];for(let i=0;i<4;i++)for(const [h,v] of K(base,i,j))out[h]=out[h].add(init[i].mul(v));
   for(let i=0;i<4;i++)ok(out[i].eq(init[i]));
 }
 let sumtv=z;
 function dfs(i,j,v,w){if(j===5){sumtv=sumtv.add(v.sub(w).abs());return;}
   const X=K(base,i,j),Y=K(bridge,i,j);
   for(let h=0;h<2;h++)dfs(X[h][0],j+1,v.mul(X[h][1]),w.mul(Y[h][1]));}
 for(let i=0;i<4;i++)dfs(i,0,init[i],init[i]);ok(sumtv.mul(half).le(drift.mul(q(5))));
 const P=A.map((a,i)=>ab(B[i]-a)+1n);
 const sgn=x=>x<0n?-1:x>0n?1:0;
 const flips=sum(T.map((w,i)=>A[i]!==0n&&sgn(A[i])!==sgn(B[i])?w*AA[i]:0n));
 const gate=sum(T.map((w,i)=>AA[i]>0n&&AA[i]<=P[i]?w*P[i]:0n));
 ok(flips<=gate);
}
console.log(n+" exact exterior-denominator, source-path and nodal budget checks");
