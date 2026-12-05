console.log(`${(() => {
const p=65537,m=x=>((x%p)+p)%p;
const I=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>+(i===j)));
const add=(A,B,s=1)=>A.map((r,i)=>r.map((v,j)=>m(v+s*B[i][j])));
const mul=(A,B)=>A.map(r=>B[0].map((_,j)=>m(r.reduce((s,v,k)=>s+v*B[k][j],0))));
function pow(a,n){let y=1;for(;n;n>>=1){if(n&1)y=m(y*a);a=m(a*a);}return y;}
function inv(A){const n=A.length,B=A.map((r,i)=>r.concat(I(n)[i]));for(let i=0;i<n;i++){let j=i;while(j<n&&!B[j][i])j++;if(j===n)return null;[B[j],B[i]]=[B[i],B[j]];let x=pow(B[i][i],p-2);
 for(let k=i;k<2*n;k++)B[i][k]=m(B[i][k]*x);
 for(let j=0;j<n;j++)if(j!==i){let v=B[j][i];for(let k=i;k<2*n;k++)B[j][k]=m(B[j][k]-v*B[i][k]);}
 }return B.map(r=>r.slice(n));}
function eq(A,B){return A.every((r,i)=>r.every((v,j)=>v===B[i][j]));}
let n=0;function ok(x){if(!x)throw Error("test "+n);n++;}
for(let d=4;d<=13;d++)for(let t=1;t<=72;t++){
 const M=I(d).map((r,i)=>r.map((v,j)=>m(i===j?31*t+i:Math.abs(i-j)===1?(i+j+3)*t:0)));
 const A=I(d).map((r,i)=>r.map((v,j)=>i<2&&j<2?m((i+j+1)*t):0));
 const B=I(d).map((r,i)=>r.map((v,j)=>i>=d-2&&j>=d-2?m((i+j+7)*t):0));
 const W=inv(M),X=inv(add(M,A,-1)),Y=inv(add(M,B,-1)),Z=inv(add(add(M,A,-1),B,-1));if(!(W&&X&&Y&&Z))continue;
 const diff=add(add(add(Z,X,-1),Y,-1),W);
 const main=add(mul(mul(mul(mul(W,A),X),B),Z),mul(mul(mul(mul(W,B),Y),A),Z));
 ok(eq(diff,main));
}
return n;
})()} exact identities`);
