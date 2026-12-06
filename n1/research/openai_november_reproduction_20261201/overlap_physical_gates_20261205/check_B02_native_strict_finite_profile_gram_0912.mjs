const p=1009,F=x=>((x%p)+p)%p;
const dot=(x,y)=>F(x.reduce((a,v,k)=>a+v*y[k],0)),cross=(u,v)=>u.map((_,i)=>F(u[(i+1)%3]*v[(i+2)%3]-u[(i+2)%3]*v[(i+1)%3]));
const pow=(x,k)=>k?F(x*pow(x,k-1)):1,inv=x=>pow(F(x),p-2);
const det=x=>{const A=x.map(r=>r.slice());let d=1;for(let i=0;i<A.length;i++){const h=A.findIndex((r,k)=>k>=i&&r[i]);if(h<0)return 0;if(h!==i){[A[h],A[i]]=[A[i],A[h]];d=F(-d);}const a=A[i][i];d=F(a*d);for(let k=i+1;k<A.length;k++){const c=F(A[k][i]*inv(a));for(let j=i;j<A.length;j++)A[k][j]=F(A[k][j]-c*A[i][j]);}}return d;};
let count=0;function ck(ok){if(!ok)throw new Error('native invariant fixture');count++;}
const mul=(a,x)=>x.map(y=>F(a*y));
const rots=[];
for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!==j)for(let a of [-1,1])for(let b of [-1,1])for(let c of [-1,1]){
 const g=[i,j,3-i-j],M=g.map((h,k)=>[0,1,2].map(l=>l===h?F([a,b,c][k]):0));if(det(M)===1)rots.push(x=>M.map(r=>dot(r,x)));
}
for(let t=1;t<=256;t++){
 const u=[1,t+7,t*t%101],v=[2,t+1,5],x=[t,1,3],w=cross(u,v);
 for(const R of rots){const U=R(u),V=R(v),X=R(x);ck(dot(u,x)===dot(U,X));ck(dot(v,x)===dot(V,X));ck(dot(w,x)===dot(cross(U,V),X));ck(dot(U,U)===dot(u,u));}
 if(det([u,v,w]))for(let m=1;m<=6;m++){
 const a=Array.from({length:m},(_,i)=>1+i+t%11),Q=a.map(x=>F(x*x)),vM=Array.from({length:m},(_,k)=>Q.map(x=>pow(x,k)));
 let d=1;for(let i=0;i<m;i++)for(let j=i+1;j<m;j++)d=F(d*(Q[j]-Q[i]));
 ck(d!==0&&det(vM)===d);
 for(let j=0;j<3;j++){
 const power=j===2?2:1,norm=dot(u,u);
 const K=Array.from({length:m},(_,k)=>a.map(h=>F(pow(h,2*k+power)*pow(norm,k))));
 if(norm){let want=d;for(let k=0;k<m;k++)want=F(want*pow(norm,k)*pow(a[k],power));ck(det(K)===want&&want!==0);}
 }
 }
}
for(let t=2;t<=73;t++)for(let m=2;m<=9;m++){
 const a=Array.from({length:m},(_,i)=>F(t+i*i));
 const b=a.map((x,i)=>inv(a.reduce((z,y,j)=>i===j?z:F(z*(x-y)),1)));
 for(let k=0;k<=m-1;k++)ck(F(b.reduce((z,w,i)=>z+w*pow(a[i],k),0))===(k===m-1?1:0));
}
console.log(count+' exact invariant-feature and Vandermonde checks passed.');
