// Exact regression for the pin resolvent identity and scalar confluent bound.
const p=1009, mod=x=>((x%p)+p)%p;
const pw=(a,n)=>n===0?1:mod(pw(mod(a*a),n>>1)*(n&1?a:1));
const inv=a=>{if(!mod(a))throw Error("zero inverse");return pw(mod(a),p-2);};
const N=4, arr=(f)=>Array.from({length:N},(_,i)=>Array.from({length:N},(_,j)=>mod(f(i,j))));
const I=arr((i,j)=>i===j?1:0);
const add=(a,b)=>arr((i,j)=>a[i][j]+b[i][j]);
const sub=(a,b)=>arr((i,j)=>a[i][j]-b[i][j]);
const mul=(a,b)=>arr((i,j)=>a[i].reduce((s,x,k)=>s+x*b[k][j],0));
const invert=a=>{
 let m=a.map((r,i)=>[...r,...I[i]]);
 for(let i=0;i<N;i++){const h=m.findIndex((r,j)=>j>=i&&r[i]);if(h<0)return;
 [m[h],m[i]]=[m[i],m[h]];const j=inv(m[i][i]);m[i]=m[i].map(v=>mod(v*j));
 for(let k=0;k<N;k++)if(k!==i){const c=m[k][i];m[k]=m[k].map((x,l)=>mod(x-c*m[i][l]));}}
 return m.map(r=>r.slice(N));
};
let checks=0;
function eq(a,b){a.forEach((r,i)=>r.forEach((x,j)=>{if(x!==b[i][j])throw Error("pin identity");checks++;}));}
for(let t=1;t<=128;t++)for(const eps of [1,-1]){
 const H=arr((i,j)=>3*(i+j+1)+7*(i*j+t)+t*t*(i===j)+t*(i===j?i:0));
 const J=arr((i,j)=>i===j?(t+7*i+1):0);
 const K=arr((i,j)=>i<=1&&j<=1?3+11*(i+j)+i*j+t:0);
 const a=sub(H,arr((i,j)=>i===j?eps*(t+4):0)),R=invert(a);
 const a1=add(a,mul(mul(J,K),J)),Rp=invert(a1);
 if(!R||!Rp)continue;
 const C=invert(add(I,mul(mul(mul(K,J),R),J)));if(!C)throw Error("unexpected singular pin block");
 eq(mul(Rp,J),mul(mul(R,J),C));
 eq(sub(Rp,R),sub(arr(()=>0),mul(mul(Rp,mul(mul(J,K),J)),R)));
}
for(let k=1n;k<=15n;k++)for(let x=1n;x<=64n;x++)for(let y=1n;y<=5n;y++){
 // s²/τ²=x/y. Verify [(1−(1+x/y)^(-k))/sqrt(x/y)]² ≤ 2/(x/y+1/k).
 const a=(x+y)**k,b=y**k;
 if((a-b)**2n*(x*k+y)>2n*a*a*x*k)throw Error("confluent scalar");
 checks++;
}
console.log(`${checks} exact local pin and confluent scalar checks passed.`);
